# Replay sparse separating vectors using integer arithmetic. No optimizer.
# To make int64 exact, bound sum of coefficient magnitudes before dot products.
from pathlib import Path
import numpy as np,json,sys
from itertools import combinations
p=Path(sys.argv[1]);pat=Path(sys.argv[2]);dir=Path(sys.argv[3]);graphs=p.read_bytes().splitlines();patterns={}
for raw in pat.read_text().splitlines():
 idx,nn,*W=map(int,raw.split());assert nn==len(W);patterns[idx]=np.array(W,dtype=np.int64)
ids=set();opens=set();minmargin=None
for f in sorted(dir.glob('column-lp-certs-t10-r1-p29-unbal-reuse.json')):
 rows=json.loads(f.read_text())
 for idx,entries,margin in rows:
  assert idx not in ids and idx in patterns
  ids.add(idx);l=graphs[idx];n=l[0]-63;adj=[set()for _ in range(n)];k=0
  for j in range(1,n):
   for i in range(j):
    if (l[1+k//6]-63)>>(5-k%6)&1:adj[i].add(j);adj[j].add(i)
    k+=1
  pairs=list(combinations(range(n),2));W=patterns[idx];assert len(W)>0;score=np.zeros(len(W),dtype=np.int64);rhs=0;total=0
  for a,c in entries:
   assert 0<=a<2*len(pairs)+4 and type(c)==int and c>=0
   total+=c;assert total<10**15
   if a>=2*len(pairs):
    v=a-2*len(pairs);E=np.array([10-min(int(w).bit_count(),21-int(w).bit_count()) for w in W],dtype=np.int64)
    D=E*(E+1)-2*np.maximum(E-v,0)
    score+=c*D;rhs+=(8+6*v)*c
    continue
   i,j=pairs[a//2];low=16 if j in adj[i]else 10;high=low if j in adj[i]or adj[i]&adj[j]else 14;d=((W>>i)^(W>>j))&1
   if a%2:score-=c*d;rhs-=c*low
   else:score+=c*d;rhs+=c*high
  assert 21*int(score.min())-rhs==margin>0
  minmargin=margin if minmargin is None else min(minmargin,margin)
 of=dir/f.name.replace('certs','open');assert of.exists();o=set(json.loads(of.read_text()));assert not opens&o;opens|=o
 print(f.name,'verified',len(rows),'cumulative',len(ids),flush=True)
assert not ids&opens
print('VERIFIED',len(ids),'certificate graphs; OPEN',sorted(opens),'not run',len(graphs)-len(ids)-len(opens),'minMargin',minmargin)

