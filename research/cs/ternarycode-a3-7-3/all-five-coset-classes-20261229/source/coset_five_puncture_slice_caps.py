"""Exact maximum code in all 4/5-coordinate restricted slices; exploit
translation by image of retained parity-check submatrix to quotient fixed values."""
from itertools import product,combinations
from collections import Counter
from coset_five_normalization import P,base
import json,time
J=json.load(open('/tmp/a373-coset-five-normalization.json'))
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
def maxclique(V):
 n=len(V);adj=[sum(1<<j for j,y in enumerate(V) if i!=j and hd(x,y)>=3) for i,x in enumerate(V)]
 best=[];nodes=0
 def dfs(P,Q):
  nonlocal best,nodes;nodes+=1
  if len(Q)+P.bit_count()<=len(best):return
  if not P:best=Q;return
  vals=[];col=[];q=P;c=0
  while q:
   c+=1;z=q
   while z:
    b=z&-z;i=b.bit_length()-1;z^=b;q^=b;z&=~adj[i];vals.append(i);col.append(c)
  for i,k in zip(vals[::-1],col[::-1]):
   if len(Q)+k<=len(best):return
   dfs(P&adj[i],Q+[i]);P&=~(1<<i)
 dfs((1<<n)-1,[])
 S=[V[i] for i in best];assert all(hd(a,b)>=3 for a,b in combinations(S,2))
 return len(S),nodes,S
def add(a,b):return tuple((x+y)%3 for x,y in zip(a,b))
def syndrome(w,H):return tuple(sum(a*b[j] for a,b in zip(w,H))%3 for j in range(3))
out=[];t=time.monotonic()
for i in [94,159,190,204]:
 r=J[i];T=base+[tuple(r['type'])];H=[P[j] for j in r['s']];best=999
 for k in (4,5):
  F=list(product(range(3),repeat=k));C=list(product(range(3),repeat=7-k))
  for cc in combinations(range(7),k):
   G=[H[j] for j in cc];B=[H[j] for j in range(7) if j not in cc];sy=[syndrome(w,G) for w in F];image=set(sy)
   shifts=Counter(min(add(syndrome(w,B),u) for u in image) for w in C);v=[];total=0
   for d,m in shifts.items():
    pool=[w for w,x in zip(F,sy) if add(x,d) in T];a,n,S=maxclique(pool);total+=m*a
    v.append(dict(shift=d,mult=m,pool=len(pool),cap=a,nodes=n,witness=S))
   out.append(dict(i=i,coords=cc,total=total,classes=v))
   if total<best:best=total;print(i,cc,'total',total,'caps',[(x['mult'],x['pool'],x['cap']) for x in v],'secs',time.monotonic()-t,flush=True)
 print('class',i,'best total',best,flush=True)
 json.dump(out,open('/tmp/a373-coset-five-puncture-slice-caps.json','w'))
