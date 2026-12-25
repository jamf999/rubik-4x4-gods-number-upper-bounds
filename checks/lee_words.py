#!/usr/bin/env python3
"""C.-H. Lee's words for stage 3 in BTM, played on our 224 states at distance 15 (Computation 5.2 of the paper).

On 20 December 2026 Lee published words of 13 or 14 moves, with compound moves, for the 56 states that are at distance 15 in Rokicki's count.
lee_words.txt is an unchanged copy of the file solver/bt49/tail/words.txt from
  C.-H. Lee, Candidate Lower Bounds and Conditional Upper Bounds on God's Number of the 4x4x4 Rubik's Cube, version 1.0.0,
  doi 10.5281/zenodo.25519972, licence CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/).
Each line has the number of a state and a word; the turn "alht" turns the layers l to h about the axis a by t quarter turns.

We count four times as many states, because we have four goals.  Our states and the shortest solutions that the second program found are in
programs/upper/btm49_review/data/old15_solved.txt.  Each state is set up as a cube with 96 coloured stickers, by the replay program of
the recheck, and all 56 words are played on it.  Exactly one of them must lead to a goal of stage 3, and it must have as many moves as our
solution.  In Lee's words the special pair is on the first axis, in our states on the third; the cube is turned accordingly."""
import collections, hashlib, importlib.util, os, sys
HERE = os.path.dirname(os.path.abspath(__file__)); REVIEW = os.path.join(HERE, "..", "programs", "upper", "btm49_review")
spec = importlib.util.spec_from_file_location("replay", os.path.join(REVIEW, "replay.py")); R = importlib.util.module_from_spec(spec)
sys.argv = ["replay.py", "none"]                                # without a known command replay.py only defines its functions
try: spec.loader.exec_module(R)
except SystemExit: pass

raw = open(os.path.join(HERE, "lee_words.txt"), "rb").read()
assert hashlib.sha256(raw).hexdigest() == "7ab5708234b64df767895f208ed4b80e3a8aef1f36d118052bfc21c8f2440fea", "not the published file"
words = {}
for line in raw.decode("ascii").splitlines():
    n, *w = line.split(); words[int(n)] = [tuple(int(d) for d in m) for m in w]
assert all(0 <= a <= 2 and 0 <= l <= h <= 3 and (l, h) != (0, 3) and 1 <= t <= 3 for w in words.values() for a, l, h, t in w)     # one block turn each
print(len(words), "words of Lee; number of moves: number of words", dict(sorted(collections.Counter(map(len, words.values())).items())))

def whole(w):
    """a word as one permutation of the 96 stickers"""
    p = list(range(96))
    for a, l, h, t in w: q = R.turn_perm((a + 2) % 3, l, h, t); p = [q[x] for x in p]
    return p
perm = {n: whole(w) for n, w in words.items()}
states = [(s, len(m)) for s, m in R.solved_lines([os.path.join(REVIEW, "data", "old15_solved.txt")])]
assert len({str(s) for s, _ in states}) == len(states)
ok, used, lengths = True, collections.Counter(), collections.Counter()
for s, ours in states:
    cube = R.cube_of(s); assert R.after2(cube)                  # a possible end of stage 2
    good = [n for n, p in perm.items() if R.legal3(R.play(cube, p)) is None]
    used.update(good); lengths[ours] += 1
    if [len(words[n]) for n in good] != [ours]: ok = False; print("DIFFERENT", s, "our solution:", ours, "Lee:", [len(words[n]) for n in good])
print(len(states), "states of ours; distance: number of states", dict(sorted(lengths.items())))
print("number of our states that one word solves: number of words", dict(collections.Counter(used.values())))
ok &= len(words) == 56 and len(states) == 224 and set(used) == set(words) and set(used.values()) == {4}
print("every state is solved by exactly one word, and this word has as many moves as our solution" if ok else "SOMETHING DIFFERS"); sys.exit(not ok)
