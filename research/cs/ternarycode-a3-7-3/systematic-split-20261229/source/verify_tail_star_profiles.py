"""Independent literal CNF+DRAT refutation of all exact minimal count-profile obstructions."""
from tail_star_profile_atlas import P,D
from cnf_counter import CNF
from mixed_projection_extension import run
from pathlib import Path
from itertools import combinations,product
import json,sys
cad=sys.argv[1];trim=sys.argv[2]
J=json.load(open('/tmp/a373-tail-star-atlas.json'));tot=0
for key,R in J.items():
 cap,n=map(int,key.strip('()').split(','));center=[0,13,26][:n];allowed=[i for i in range(27) if all(D[i][j]>=2 for j in center)]
 for r,q in enumerate(R['minimal']):
  counts=sum(q,[]);C=CNF(0);X=[{i:C.var() for i in allowed} for _ in range(8)]
  for j in range(8):
   C.exact(list(X[j].values()),counts[j])
   for a,b in combinations(allowed,2):
    if D[a][b]<3:C.add(-X[j][a],-X[j][b])
  for j,k in combinations(range(8),2):
   d=1 if j//2==k//2 else 2
   for a,b in product(allowed,repeat=2):
    if D[a][b]+d<3:C.add(-X[j][a],-X[k][b])
  f=Path(f'/tmp/a373-tail-star-{cap}-{n}-{r}.cnf');C.dump(f);rc,ok,sec,o=run(f,cad,trim,5);assert rc==20 and ok,(cap,n,r,rc);tot+=1
  print(cap,n,r,q,'VERIFIED',round(sec,4),flush=True)
print('total',tot,'independent DRAT refutations')
