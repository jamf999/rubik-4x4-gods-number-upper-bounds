// goodlist.h -- the list of good classes: "author:CLASSFILE:MAP" = classes the author marks covered; otherwise the result file of prove.cpp (result 0 = proved).
#pragma once
#include "stage2.h"
namespace zr {
static vector<int> readGoodList(const string& arg) {
  vector<int> good;
  if (!arg.compare(0, 7, "author:")) {
    const string s = arg.substr(7);
    const size_t c = s.rfind(':');
    Up4Map M(s.substr(c + 1).c_str());
    for (auto& a : readAuthorClasses(s.substr(0, c).c_str(), M))
      if (a.st == 'c') good.push_back(klassOf[a.q]);
  } else {
    FILE* f = fopen(arg.c_str(), "r");
    REQ(f, "cannot read %s", arg.c_str());
    char line[600];
    int k, h, r;
    while (fgets(line, sizeof line, f))
      if (strchr(line, '\n') && sscanf(line, "%d %d %d", &k, &h, &r) == 3 && r == 0) good.push_back(k);
    fclose(f);
  }
  std::sort(good.begin(), good.end());
  REQ(std::unique(good.begin(), good.end()) == good.end(), "a class twice");
  return good;
}
}  // namespace zr
