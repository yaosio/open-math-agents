"""Install all orientations of the 10/11-word minimal 3D obstructions in all
90 3D slices of a 5D puncture master. The existing 6–8 atlas covers smaller
patterns; larger patterns checked lazily."""
from projected_dense3_filter import S
from itertools import permutations,product
from pathlib import Path
import json,time,sys
kind=sys.argv[1];A=json.load(open(f'/tmp/a373-global-projected-five-{kind}-anchors.json'))['pids'];A=set(A)
F=list(product(range(3),repeat=3));idx={w:i for i,w in enumerate(F)}
maps=[tuple(idx[tuple(p[w[j]] for p,j in zip(pp,q))] for w in F) for q in permutations(range(3)) for pp in product(permutations(range(3)),repeat=3)]
P=set()
for k,m in (tuple(map(int,x.split())) for x in open('/tmp/a373-projected-dense3-minimal.tsv')):
 if k not in (10,11):continue
 I=[i for i in range(27) if m>>i&1];P.update(tuple(sorted(g[i] for i in I)) for g in maps)
assert len(P)==3564+3240
old=Path(f'/tmp/a373-global-projected-five-{kind}-edge-master.cnf');new=Path(f'/tmp/a373-global-projected-five-{kind}-dense3-master.cnf')
with old.open() as f,new.open('w') as o:
 h=f.readline().split();print('p','cnf',h[2],int(h[3])+len(P)*len(S),file=o)
 for l in f:o.write(l)
 for ids in S:
  for p in P:print(*(str(-ids[i]-2) for i in p if ids[i] not in A),'0',file=o)
print('pattern orientations',len(P),'slices',len(S),'new clauses',len(P)*len(S),'new file size',new.stat().st_size)
