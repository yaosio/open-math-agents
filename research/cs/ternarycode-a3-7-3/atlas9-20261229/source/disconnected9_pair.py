"""Complete disconnected size-nine obstructions with a two-vertex component."""
from verify_connected_atlas import *
from itertools import combinations,product
F0=[tuple(map(int,w)) for w in F];ix={w:i for i,w in enumerate(F0)};a,b=0,81
P=[x for x in range(243) if E[a,x]>=2 and E[b,x]>=2]
C=[x for x in P if E[a,x]==2 and E[b,x]==2];A=[x for x in P if E[a,x]==2 and E[b,x]>2];B=[x for x in P if E[b,x]==2 and E[a,x]>2]
assert len(C)==8
raw=0;star=0;bad={};imposs=0;t=time.monotonic()
candidates=[]
for n in [5,6,7]:
 for U in combinations(C,n):
  if n==5:
   for x,y in product(A,B):candidates.append(tuple(sorted(U+(x,y))))
  elif n==6:
   for x in set(P)-set(C):candidates.append(tuple(sorted(U+(x,))))
  else:candidates.append(U)
for O in candidates:
 Q=(a,b)+O;raw+=1
 if max(sum(N[x,y] for y in Q) for x in Q)>4:star+=1;continue
 if feasible(Q):continue
 imposs+=1
 if all(feasible(Q[:j]+Q[j+1:]) for j in range(9)):bad[canonical(Q)]=Q
print('d2 common',len(C),'single',len(A),len(B),'raw',raw,'star',star,'infeasible',imposs,'minimal',len(bad),'time',time.monotonic()-t,flush=True)
json.dump([[F0[x] for x in q] for q in bad.values()],open('/tmp/a373-disconnected9-pair-bad.json','w'),indent=2)
