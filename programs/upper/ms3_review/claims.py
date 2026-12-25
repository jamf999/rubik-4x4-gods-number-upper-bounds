#!/usr/bin/env python3
"""claims.py <my log> <metric: sstm|obtm|btm|btm33>  -- compares the LAYER lines of a finished run with the author's layer counts, and these with the
author's log. Exit code 0 only if everything agrees."""
import os, re, sys
CLAIM = {
 'sstm': [4,12,160,1676,18660,211448,2382216,27315600,314794288,3560966264,38598242136,388883168976,3186856984936,14331348956376,10179455370632,36245666616],
 'obtm': [4,12,136,1424,14272,136892,1325780,13117156,131479736,1291173056,12284661076,112703487376,920140388844,5527990171852,15510364614384,6072735852016,7637655984],
 'btm': [4,12,196,2400,31256,411236,5394424,71473680,937808584,11898095880,143836041800,1520540889888,10286905051488,15835737719904,365361159024,224],
 'btm33': [4,12,228,2992,41320,582836,8123724,114252464,1582278324,20834004380,255129104960,2549899099380,13887737605312,11417898740608,32090243456]}
AUTHOR_LOG = {'sstm': 'full_run_sstm.log', 'obtm': 'full_run_obtm_D16.log', 'btm': 'full_run_D15.log', 'btm33': 'btm_compound/logs/full_run_btmc_D14.log'}
want = CLAIM[sys.argv[2]]
assert sum(want) == 28165294080000, 'the claimed layers do not add up'
# the numbers above must be the ones in the "depth N: X states" lines of the author's log
name = AUTHOR_LOG[sys.argv[2]]
author = {}
for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', name)):
    m = re.match(r'depth\s+(\d+):\s+(\d+) states', l)
    if m: author.setdefault(int(m[1]), set()).add(int(m[2]))
same = author == {d: {x} for d, x in enumerate(want)}
print("the author's log ../%s has %s" % (name, 'the same %d layers' % len(want) if same else 'OTHER LAYERS: %s' % author))
got = {}
for l in open(sys.argv[1]):
    m = re.match(r'LAYER\s+(\d+)\s+(\d+)', l)
    if m: got[int(m[1])] = int(m[2])
while got and got[max(got)] == 0: del got[max(got)]
ok = same and len(got) == len(want)
for d in range(max(len(want), len(got))):
    a, b = got.get(d), want[d] if d < len(want) else None
    ok &= a == b
    print('%2d %20s %20s %s' % (d, a, b, 'same' if a == b else 'DIFFERENT'))
print('ALL LAYERS AGREE' if ok else 'NOT ALL LAYERS AGREE')
sys.exit(0 if ok else 1)
