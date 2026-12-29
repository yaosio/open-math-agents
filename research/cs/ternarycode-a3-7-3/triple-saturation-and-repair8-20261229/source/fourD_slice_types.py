"""Exact local 4D d3 no-full-triple slice types, count all subsets through size6."""
from itertools import product,combinations
from collections import Counter
import json,time
F=list(product(range(3),repeat=4));D=[[sum(a!=b for a,b in zip(x,y)) for y in F] for x in F];N=[sum(1<<j for j in range(81) if D[i][j]>=3) for i in range(81)]
B=[[sum(1<<i for i,w in enumerate(F) if w[k]==v) for v in range(3)] for k in range(4)]
H=Counter();t=time.monotonic()
def dfs(Q,R,W,e4,T):
 m=len(W);H[(m,m*(m-1)//2-e4,e4,*T)]+=1
 if m==6:return
 while R:
  b=R&-R;R-=b;i=b.bit_length()-1
  if any((Q&B[k][F[i][k]]).bit_count()>=2 for k in range(4)):continue
  v=[D[i][j]==4 for j in W];S=T.copy()
  for x,y in combinations(range(m),2):S[int(v[x])+int(v[y])+(D[W[x]][W[y]]==4)]+=1
  dfs(Q|b,R&N[i],W+[i],e4+sum(v),S)
dfs(0,(1<<81)-1,[],0,[0]*4)
for ty,n in sorted(H.items()):print(ty,n)
print('total',sum(H.values()),'types',len(H),'seconds',time.monotonic()-t)
json.dump([[list(t),n] for t,n in sorted(H.items())],open('/tmp/a373-fourD-slice-types.json','w'))
