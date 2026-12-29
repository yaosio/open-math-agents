"""Independent orbit count using all permutations and literal support columns."""
from itertools import combinations,permutations
from ast import literal_eval
from pathlib import Path
import sys,math
S=list(combinations(range(7),4));ix={s:i for i,s in enumerate(S)}
P=[[ix[tuple(sorted(p[i] for i in s))] for s in S] for p in permutations(range(7))]
k=int(sys.argv[1]);missing=35-k
path=Path(f'/tmp/a373-w4missing-{k}-build.log')
if not path.exists():
 print('Generate and capture build log first');quit(1)
seen=set()
for line in path.read_text().splitlines()[1:]:
 z=literal_eval(line[line.index('('):line.index(')')+1]);orb={tuple(sorted(p[i] for i in z)) for p in P}
 assert not seen&orb;seen.update(orb)
print(k,'independent orbit union',len(seen),'expected',math.comb(35,missing))
assert len(seen)==math.comb(35,missing)
