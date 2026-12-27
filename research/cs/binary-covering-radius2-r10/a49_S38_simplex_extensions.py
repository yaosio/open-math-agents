"""S38 necessary check: B12 simplex +3 extras and T19 simplex +10 extras with rectangle budget37."""
from itertools import combinations,product
from collections import Counter
import json,time
X={0,1,2,4,8,16,32,64,128};D=Counter(x^y for x,y in combinations(X,2))
out=[];start=time.monotonic()
for a,b,c in product(range(9),repeat=3):
 if not a<=b<=c:continue
 d=8-a-b-c
 if d<0:continue
 V=[1]*a+[2]*b+[4]*c+[7]*d
 Y={sum((1<<i)for i,v in enumerate(V)if v>>j&1)for j in range(3)}
 if len(Y)!=3 or Y&X:continue
 B=X|Y;mB=Counter(x^y for x,y in combinations(B,2));base=sum(mB[h]*v for h,v in D.items())
 if base>37:continue
 # The other ten T_W points must have total additional rectangle count≤37-base.
 cost={z:sum(mB[x^z]for x in X)for z in range(256)if z not in X}
 C=sorted(z for z,v in cost.items()if v<=37-base)
 adj=[sum(1<<i for i,w in enumerate(C)if w!=z and not mB[z^w])for z in C]
 budget=37-base
 print('shape',(a,b,c,d),'B extras',Y,'base',base,'budget',budget,'candidate count',len(C),'costs',Counter(cost[z]for z in C),flush=True)
 nodes=0
 # Exact clique feasibility with coloring bound, target10.
 def color_sort(P):
  colors=[];order=[];bound=[];k=0
  while P:
   k+=1;Q=P
   while Q:
    l=Q&-Q;v=l.bit_length()-1;P^=l;Q^=l;Q&=~adj[v]
    order.append(v);bound.append(k)
  return order,bound
 def clique(P,target):
  nonlocal_dummy=None
  global nodes
  nodes+=1
  if target<=0:return []
  if P.bit_count()<target:return None
  O,Bd=color_sort(P)
  for v,b in zip(reversed(O),reversed(Bd)):
   if b<target:return None
   if P>>v&1:
    r=clique(P&adj[v],target-1)
    if r is not None:return [v]+r
    P^=1<<v
  return None
 zero=sum(1<<i for i,z in enumerate(C)if cost[z]==0)
 witness=clique(zero,10)
 special='zero'
 if witness is None and budget==1:
  for i,z in enumerate(C):
   if cost[z]==1:
    p=clique(zero&adj[i],9)
    if p is not None:witness=[i]+p;special='one vertex';break
  if witness is None:
   for i,j in combinations(range(len(C)),2):
    if cost[C[i]]==cost[C[j]]==0 and mB[C[i]^C[j]]==1:
     p=clique(zero&adj[i]&adj[j],8)
     if p is not None:witness=[i,j]+p;special='one edge';break
 print('  nodes',nodes,'witness',None if witness is None else [C[i]for i in witness],special,flush=True)
 if witness is not None:out.append({'shape':[a,b,c,d],'B':sorted(B),'T':sorted(X|{C[i]for i in witness})})
print('remaining',len(out),'seconds',time.monotonic()-start)
json.dump(out,open('a49-S38-simplex-survivors.json','w'))
