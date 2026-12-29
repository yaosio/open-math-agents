"""Exact upper bound for adjacent distance-three fiber in complement of radius-one balls of a six-word fiber."""
from itertools import product
from collections import Counter
W=list(product(range(3),repeat=4));D=[[sum(a!=b for a,b in zip(x,y)) for y in W] for x in W];A=[sum(1<<j for j in range(81) if D[i][j]>=3) for i in range(81)]
def mc(p):
 best=0
 def dfs(p,n):
  nonlocal best
  best=max(best,n)
  while p:
   if n+p.bit_count()<=best:return
   x=p&-p;p-=x;i=x.bit_length()-1;dfs(p&A[i],n+1)
 dfs(p,0);return best
L=[list(map(int,l.split())) for l in open('/tmp/a373-sixD.txt')];R=[]
for i,x in enumerate(L,201):
 assert min(D[a][b] for a in x for b in x if a!=b)>=3
 h=sum(1<<j for j in range(81) if min(D[j][a] for a in x)>=2);assert h.bit_count()==27;R.append((i,mc(h)))
print('exact adjacent cap distribution',Counter(b for i,b in R));open('/tmp/a373-D6-adjcap.txt','w').write('\n'.join(f'{i} {b}' for i,b in R)+'\n')
