// describe.cpp -- turns states of the search (journal lines "T ..." and deepest.txt lines "D ...") into physical descriptions for plain.cpp
//   describe <file> <T|D> <how many, evenly spread> <A of the run>
#include <fstream>
#include <iostream>
#include <sstream>
#include "model.h"
int main(int ac, char** av) {
  CHECK(ac == 5, "usage: describe <file> <T|D> <count> <A>");
  Model M(2);
  std::ifstream in(av[1]);
  std::vector<std::string> v;
  std::string s;
  while (std::getline(in, s))
    if (!s.empty() && s[0] == av[2][0] && s[1] == ' ') v.push_back(s);
  size_t want = atoi(av[3]);
  int A = atoi(av[4]);
  for (size_t i = 0; i < want && i < v.size(); i++) {
    const std::string& l = v[want >= v.size() ? i : i * v.size() / want + v.size() / want / 2];
    std::istringstream is(l);
    std::string t, res;
    int k;
    u32 c;
    is >> t >> k >> c;
    int p[12];
    for (int& x : p) is >> x;
    is >> res;
    CHECK((bool)is, "line %s", l.c_str());
    if (res[0] != '>' && atoi(res.c_str()) == A + 1) res = "<=" + res;  // the first level the passes can see
    printf("S %s%d_%zu %s |", av[2], k, i, res.c_str());
    auto g = [](int x) { return (x + 3) / 2; };
    for (int j = 0; j < 12; j++) {
      const V3 &a = M.lowPos[j], &b = M.highPos[p[j]];
      printf(" %d %d %d > %d %d %d", g(a[0]), g(a[1]), g(a[2]), g(b[0]), g(b[1]), g(b[2]));
    }
    printf(" |");
    int q[3] = {M.pat70[c / 1680], M.pat70[c / 24 % 70], M.patF[c / 2 % 12]};
    const char* nm[3] = {"UD", "RL", "FB"};
    for (int a = 0; a < 3; a++)
      for (int j = 0; j < 8; j++) {
        const V3& x = M.spots[a][j];
        printf(" %d %d %d %c", g(x[0]), g(x[1]), g(x[2]), nm[a][q[a] >> j & 1]);
      }
    printf(" | %d\n", (int)(c & 1));
  }
}
