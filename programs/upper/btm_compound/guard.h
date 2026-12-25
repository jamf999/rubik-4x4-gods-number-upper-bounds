// guard.h -- for dist33.cpp: memory cap, timing, a small parallel loop, a hash table.
#pragma once
#include <mach/mach.h>
#include <atomic>
#include <chrono>
#include <cstdarg>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>
typedef uint8_t u8;
typedef uint32_t u32;
typedef uint64_t u64;

static const u64 CAP = 3000000000ull;  // bytes; the machine allows 7 GB per job, dist33 needs about 2
static const int THREADS = getenv("HT_THREADS") ? atoi(getenv("HT_THREADS")) : 6;
static const auto CLOCK0 = std::chrono::steady_clock::now();
static double secs() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - CLOCK0).count(); }
[[noreturn]] static void stop(const char* f, ...) {
  va_list a;
  va_start(a, f);
  printf("REVIEW STOPPED: ");
  vprintf(f, a);
  printf("\n");
  fflush(stdout);
  va_end(a);
  _Exit(1);
}
#define NEED(x, ...) do { if (!(x)) stop(__VA_ARGS__); } while (0)
static u64 footprint() {
  task_vm_info_data_t v;
  mach_msg_type_number_t n = TASK_VM_INFO_COUNT;
  return task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&v, &n) == KERN_SUCCESS ? v.phys_footprint : 0;
}
static std::atomic<u64> peak(0);
static void guardMemory() {  // stops the program when its footprint passes CAP
  std::thread([] {
    for (;;) {
      u64 f = footprint();
      if (f > peak) peak = f;
      if (f > CAP) stop("memory footprint %.2f GB passes the cap", f / 1e9);
      std::this_thread::sleep_for(std::chrono::milliseconds(50));
    }
  }).detach();
}
static void claim(u64 bytes) { NEED(footprint() + bytes < CAP, "an allocation of %.2f GB would pass the memory cap", bytes / 1e9); }
template <class F> static void parallel(size_t n, size_t chunk, F f) {  // f(first, last, thread)
  std::atomic<size_t> next(0);
  std::vector<std::thread> th;
  for (int t = 0; t < THREADS; t++)
    th.emplace_back([&, t] {
      for (;;) {
        size_t a = next.fetch_add(chunk);
        if (a >= n) return;
        f(a, std::min(n, a + chunk), t);
      }
    });
  for (auto& x : th) x.join();
}

// open addressing table of 60-bit keys with a 4-bit depth; safe for concurrent add()
struct Table {
  std::vector<std::atomic<u64>> slot;
  u64 mask;
  std::atomic<u64> used{0};
  static constexpr u64 KEY = (1ull << 60) - 1, NONE = ~0ull;
  explicit Table(int bits) : mask((1ull << bits) - 1) {
    claim(8ull << bits);
    slot = std::vector<std::atomic<u64>>(1ull << bits);
    for (auto& s : slot) s.store(NONE, std::memory_order_relaxed);
  }
  static u64 mix(u64 k) {
    k ^= k >> 31;
    k *= 0x7fb5d329728ea185ull;
    k ^= k >> 27;
    k *= 0x81dadef4bc2dd44dull;
    return k ^ k >> 33;
  }
  bool add(u64 key, int depth) {  // true if the key was not there
    u64 v = (u64)depth << 60 | key;
    for (u64 i = mix(key) & mask;; i = (i + 1) & mask) {
      u64 s = slot[i].load(std::memory_order_relaxed);
      if (s == NONE) {
        if (slot[i].compare_exchange_strong(s, v, std::memory_order_relaxed)) {
          u64 u = ++used;
          NEED(u < mask - mask / 8, "table is full");
          return true;
        }
      }
      if ((s & KEY) == key) return false;
    }
  }
  int find(u64 key) const {  // depth, or -1
    for (u64 i = mix(key) & mask;; i = (i + 1) & mask) {
      u64 s = slot[i].load(std::memory_order_relaxed);
      if (s == NONE) return -1;
      if ((s & KEY) == key) return s >> 60;
    }
  }
};
