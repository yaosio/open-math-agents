from itertools import permutations
from pathlib import Path
import sys
root=Path(sys.argv[1])
G=[tuple(a^sum(1<<p[j] for j in range(4) if i>>j&1) for i in range(16)) for a in range(16) for p in permutations(range(4))]
allp=set()
for m in range(1<<16):
    if m.bit_count()==12:allp.add(min(sum(1<<T[i] for i in range(16) if m>>i&1) for T in G))
closed={int(f.name.split('-')[2]) for f in root.glob('shuffle4-palette-*-patterns.txt')}
assert len(allp)==19 and len(closed)==11 and closed<=allp
assert allp-closed=={8183,8187,8190,15869,16380,6143,7167,4095}
print('Closed:',sorted(closed),'Open:',sorted(allp-closed))
