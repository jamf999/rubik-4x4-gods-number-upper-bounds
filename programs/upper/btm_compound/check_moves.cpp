// check_moves.cpp -- prints what the 33 moves of ../merged_stage3_btmc.cpp do to random states, for "compounds.py moves", which repeats every
// state change on real sticker cubes.  Lines: "M ax i j t  state  state", "C ax t  state  state" (compound, outer layers turned by t), "G goals".
//
//   clang++ -O3 -std=c++17 -mcpu=native -o "$TMPDIR/check_moves" check_moves.cpp && "$TMPDIR/check_moves" 50 > "$TMPDIR/moves.txt"
//   python3 -I compounds.py moves "$TMPDIR/moves.txt"
#pragma clang diagnostic ignored "-Wreturn-type"  // the main() of that file has no return statement, which is fine under that name only
#define main merged_stage3_btmc_main
#include "../merged_stage3_btmc.cpp"
#undef main
int main(int ac, char** av) {
  const int n = ac > 1 ? atoi(av[1]) : 50;
  setupGeometry();
  mt19937_64 rng(2025);
  auto state = [](const St& s) {
    for (int i = 0; i < 12; i++) printf(" %d", s.p[i]);
    printf("  %d", s.c);
  };
  printf("G");
  for (int g : goals) printf(" %d", g);
  printf("\n");
  for (auto& m : mvs)
    for (int k = 0; k < n; k++) {
      const bool compound = m.i == 1 && m.j == 2 && m.t != 2;
      if (compound) printf("C %d %d ", m.ax, 4 - m.t);
      else printf("M %d %d %d %d ", m.ax, m.i, m.j, m.t);
      St s = randomState(rng);
      state(s);
      state(app(m, s));
      printf("\n");
    }
  return 0;
}
