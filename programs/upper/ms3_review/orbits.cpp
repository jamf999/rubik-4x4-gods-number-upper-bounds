// orbits.cpp -- orbits <deepest.txt> [33]: applies the 64 symmetries to every listed state ("D class rep pi... depth") and counts the different states
#include <fstream>
#include <iostream>
#include <set>
#include <sstream>
#include "model.h"
int main(int ac, char** av) {
  CHECK(ac >= 2, "usage: orbits <file> [33]");
  Model M(2, ac > 2);
  std::ifstream in(av[1]);
  std::string l;
  std::set<std::vector<int>> all;
  size_t n = 0, sum = 0;
  while (std::getline(in, l)) {
    if (l.empty() || l[0] != 'D') continue;
    std::istringstream is(l);
    std::string t;
    int k, d;
    u32 c;
    P12 p;
    is >> t >> k >> c;
    for (int i = 0; i < 12; i++) {
      int x;
      is >> x;
      p[i] = x;
    }
    is >> d;
    CHECK((bool)is, "line %s", l.c_str());
    std::set<std::vector<int>> o;
    for (auto& s : M.sym) {
      P12 q = applyT(s.t, p);
      std::vector<int> v{(int)s.c[c]};
      for (int i = 0; i < 12; i++) v.push_back(q[i]);
      o.insert(v);
    }
    printf("class %d, depth %d: %zu states\n", k, d, o.size());
    for (auto& v : o) all.insert(v);
    n++;
    sum += o.size();
  }
  printf("%zu lines, %zu different states, %s\n", n, all.size(), sum == all.size() ? "no two lines are equivalent" : "some lines are equivalent");
}
