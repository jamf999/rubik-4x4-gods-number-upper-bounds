// util.h -- memory cap, threads, checks
#pragma once
#include <mach/mach.h>
#include <sys/mman.h>
#include <unistd.h>
#include <atomic>
#include <chrono>
#include <cstdarg>
#include <cstdio>
#include <cstdlib>
#include <mutex>
#include <thread>
#include <vector>
static double now() {
  static const auto t0 = std::chrono::steady_clock::now();
  return std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
}
[[noreturn]] __attribute__((format(printf, 1, 2))) static void die(const char* f, ...) {
  va_list a;
  va_start(a, f);
  fflush(stdout);
  printf("STOPPED: ");
  vprintf(f, a);
  printf("\n");
  fflush(stdout);
  va_end(a);
  _exit(2);
}
#define NEED(x, ...) \
  do {               \
    if (!(x)) die(__VA_ARGS__); \
  } while (0)
static size_t memNow() {
  task_vm_info_data_t v;
  mach_msg_type_number_t n = TASK_VM_INFO_COUNT;
  return task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&v, &n) == KERN_SUCCESS ? v.phys_footprint : 0;
}
static std::atomic<size_t> memPeak{0};
static size_t memCap = 0;
static int NT = 6;
// every program calls this first: it ends itself when it uses more memory than its cap
static void guard(double capGB, int threads) {
  now();
  if (getenv("R_THREADS")) threads = atoi(getenv("R_THREADS"));
  NT = threads;
  memCap = size_t(std::min(capGB, 6.9) * 1e9);
  setvbuf(stdout, nullptr, _IOLBF, 0);
  std::thread([] {
    for (;;) {
      const size_t m = memNow();
      if (m > memPeak) memPeak = m;
      if (m > memCap) die("memory %.2f GB is over the cap of %.2f GB", m / 1e9, memCap / 1e9);
      std::this_thread::sleep_for(std::chrono::milliseconds(50));
    }
  }).detach();
}
template<class F> static void par(size_t n, size_t chunk, F f) {  // f(begin, end, thread)
  std::atomic<size_t> next{0};
  std::vector<std::thread> t;
  for (int k = 0; k < NT; k++)
    t.emplace_back([&, k] {
      for (size_t a; (a = next.fetch_add(chunk)) < n;) f(a, std::min(n, a + chunk), k);
    });
  for (auto& x : t) x.join();
}
template<class T> struct Big {  // zeroed memory, not touched before use, checked against the cap
  T* p = nullptr;
  size_t n = 0;
  void make(size_t m) {
    NEED(memNow() + m * sizeof(T) < memCap, "no room for %.2f GB", m * sizeof(T) / 1e9);
    p = (T*)mmap(nullptr, m * sizeof(T), PROT_READ | PROT_WRITE, MAP_ANON | MAP_PRIVATE, -1, 0);
    NEED(p != MAP_FAILED, "mmap");
    n = m;
  }
  void drop() {
    if (p) munmap(p, n * sizeof(T));
    p = nullptr;
    n = 0;
  }
  T& operator[](size_t i) { return p[i]; }
  const T& operator[](size_t i) const { return p[i]; }
};
