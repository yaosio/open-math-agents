from itertools import product
from collections import Counter
import time
F=list(product(range(3),repeat=4));E=[[sum(a!=b for a,b in zip(u,v)) for v in F] for u in F];A=[{j for j,d in enumerate(row) if d>=3} for row in E]
ref={}
for l in open('/tmp/a373-triple-fiber-polynomial.txt'):
 w,k,t,n=map(int,l.split());ref.setdefault(w,{})[k,t]=n
for w in range(4):
 P=[i for i in range(81) if min(E[i][0],E[i][39],E[i][78])+w>=3];t0=time.monotonic();R=Counter()
 def rec(Q,V,f):
  R[len(Q),sum(x==3 for x in f)]+=1
  if len(Q)==9:return
  for j,x in enumerate(V):
   z=f[:];z[F[x][3]]+=1
   rec(Q+[x],[y for y in V[j+1:] if y in A[x]],z)
 rec([0,39,78] if w==0 else [],P,[3,0,0] if w==0 else [0,0,0])
 assert R==ref[w],(w,R,ref[w]);print(w,sum(R.values()),'sec',time.monotonic()-t0,flush=True)
