// com.h -- threads, clock, memory cap, mask permutations.  Shared by the programs of this folder.
#pragma once
#include "geo.h"
#include <mach/mach.h>
#include <unistd.h>
#include <algorithm>
#include <atomic>
#include <chrono>
#include <cstdarg>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <mutex>
#include <string>
#include <thread>
#include <vector>
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
static const u32 ALL24 = 0xffffff;
static const std::chrono::steady_clock::time_point START = std::chrono::steady_clock::now();
static double secs() { return std::chrono::duration<double>(std::chrono::steady_clock::now() - START).count(); }
[[noreturn]] static void fail(const char* f, ...) { va_list a; va_start(a, f); fflush(stdout); printf("\nABORT: "); vprintf(f, a); printf("\n"); fflush(stdout); va_end(a); _exit(3); }
#define NEED(c, ...) do { if (!(c)) fail(__VA_ARGS__); } while (0)
static int THREADS = getenv("THREADS") ? atoi(getenv("THREADS")) : 8;
template <class F> static void parfor(size_t n, size_t chunk, F f) {      // f(index, thread)
  std::atomic<size_t> next(0); std::vector<std::thread> pool;
  for (int t = 0; t < THREADS; t++) pool.emplace_back([&, t] { for (;;) { size_t a = next.fetch_add(chunk); if (a >= n) break; size_t b = std::min(n, a + chunk); for (size_t i = a; i < b; i++) f(i, t); } });
  for (auto& t : pool) t.join();
}
static u64 memNow() { task_vm_info_data_t v; mach_msg_type_number_t n = TASK_VM_INFO_COUNT; return task_info(mach_task_self(), TASK_VM_INFO, (task_info_t)&v, &n) == KERN_SUCCESS ? v.phys_footprint : 0; }
static std::atomic<u64> memPeak(0);
static void memCap(double gb) {                                           // abort when the program's own memory passes gb (never above 7)
  NEED(gb <= 7, "cap above 7 GB");
  std::thread([gb] { for (;;) { u64 m = memNow(); if (m > memPeak) memPeak = m; if (m > gb * 1e9) fail("%.2f GB of memory, cap %.2f GB", m / 1e9, gb); std::this_thread::sleep_for(std::chrono::milliseconds(40)); } }).detach();
}
struct Pos {                                                             // a permutation of 24 places acting on 24-bit masks
  u32 a[256], b[256], c[256];
  Pos() {}
  explicit Pos(const u8* p) { for (int v = 0; v < 256; v++) { a[v] = b[v] = c[v] = 0; for (int k = 0; k < 8; k++) if (v >> k & 1) { a[v] |= 1u << p[k]; b[v] |= 1u << p[k + 8]; c[v] |= 1u << p[k + 16]; } } }
  u32 operator()(u32 m) const { return a[m & 255] | b[m >> 8 & 255] | c[m >> 16]; }
};
static const char* METRIC[3] = {"SSTM", "OBTM", "BTM"};
static int pop(u32 x) { return __builtin_popcount(x); }
static u32 pack(u32 v, u32 m) { u32 r = 0; for (int k = 0; m; m &= m - 1, k++) if (v & (m & -m)) r |= 1u << k; return r; }     // bits of v at the places of m, closed up
static u32 spread(u32 v, u32 m) { u32 r = 0; for (; m; m &= m - 1, v >>= 1) if (v & 1) r |= m & -m; return r; }                 // inverse
