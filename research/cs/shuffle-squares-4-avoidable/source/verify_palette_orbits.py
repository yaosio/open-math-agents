"""Check that the explicit certificate files cover every 11-vertex palette."""
from itertools import permutations
from pathlib import Path
import sys
root=Path(sys.argv[1]) if len(sys.argv)>1 else Path('/tmp')
files=list(root.glob('shuffle4-palette-*-patterns.txt'))
R={int(f.name.split('-')[2]) for f in files}
assert len(R)==27
G=[tuple(a^sum(1<<p[j] for j in range(4) if i>>j&1) for i in range(16)) for a in range(16) for p in permutations(range(4))]
seen=set()
for m in R:
    assert m.bit_count()==11
    orbit={sum(1<<T[i] for i in range(16) if m>>i&1) for T in G}
    assert min(orbit)==m and not (seen&orbit)
    seen|=orbit
assert len(seen)==4368 and all(m.bit_count()==11 for m in seen)
print('27 disjoint orbits cover all 4368 eleven-vertex palettes.')
