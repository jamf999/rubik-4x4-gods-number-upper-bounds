#!/usr/bin/env python3
"""The group that the axiom `cube3_diameter` speaks about is the group of the 3x3x3 cube.

The six outer quarter turns of the Lean model act on the 24 corner stickers and the 24 wing places.  The order of the
group they generate, computed with the Schreier-Sims algorithm, is 43,252,003,274,489,856,000, the number of
positions of the 3x3x3 cube.  (From the solved cube the two wings of an edge stay together under face turns, so a wing
place is the same as an edge with a side.)  As a control, the middle layers are added: the order must change."""
import lean_model as L
N = 48
def perm(v, a):
    g = L.turn(a, v); return tuple(g[0]) + tuple(24 + x for x in g[1])
def mul(p, q): return tuple(p[x] for x in q)                     # q first
def inv(p):
    r = [0] * N
    for i, x in enumerate(p): r[x] = i
    return tuple(r)
ONE = tuple(range(N))
class Chain:
    """stabiliser chain by the deterministic Schreier-Sims algorithm"""
    def __init__(self, depth=0): self.p, self.gens, self.orb, self.next = None, [], {}, None
    def contains(self, g):
        if self.p is None: return g == ONE
        x = g[self.p]
        return x in self.orb and self.next.contains(mul(inv(self.orb[x]), g))
    def add(self, g):
        if self.contains(g): return
        if self.p is None:
            self.p = next(i for i in range(N) if g[i] != i); self.orb = {self.p: ONE}; self.next = Chain()
        self.gens.append(g); todo = [(x, h) for x in list(self.orb) for h in [g]]
        while todo:
            x, h = todo.pop(); u = self.orb[x]; y = h[x]
            if y not in self.orb:
                self.orb[y] = mul(h, u); todo += [(y, k) for k in self.gens]
            else: self.next.add(mul(inv(self.orb[y]), mul(h, u)))
    def order(self): return 1 if self.p is None else len(self.orb) * self.next.order()
def order(gens):
    c = Chain()
    for g in gens: c.add(g)
    return c.order()
if __name__ == "__main__":
    outer = [perm((1, 0, 0, 0), a) for a in range(3)] + [perm((0, 0, 0, 1), a) for a in range(3)]
    n = order(outer); want = 43252003274489856000
    print("order of the group of the outer turns:", f"{n:,}", "= the 3x3x3 cube" if n == want else "WRONG"); assert n == want
    m = order(outer + [perm((0, 1, 0, 0), 0)])
    print("control, with one inner turn added:   ", f"{m:,}"); assert m > n
