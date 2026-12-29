"""Exact max size of two suffix fibers (cross-distance >=2) in the 27 holes of a size6 D-fiber."""
from itertools import product
from collections import Counter
W=list(product(range(3),repeat=4));D=[[sum(a!=b for a,b in zip(x,y)) for y in W] for x in W]
R=[]
for i,line in enumerate(open('/tmp/a373-sixD.txt'),201):
 F=list(map(int,line.split()));H=[x for x in range(81) if min(D[x][y] for y in F)>=2];assert len(H)==27
 A=[sum(1<<j for j,y in enumerate(H) if D[x][y]>=3) for x in H];B=[sum(1<<j for j,y in enumerate(H) if D[x][y]>=2) for x in H];end=(1<<27)-1;best=0;mx=0
 def maxcl(P):
  best=0
  def dfs(P,d):
   nonlocal best
   best=max(best,d)
   while P:
    if d+P.bit_count()<=best:return
    x=P&-P;P-=x;dfs(P&A[x.bit_length()-1],d+1)
  dfs(P,0);return best
 def walk(P,Q,s):
  global best,mx
  b=maxcl(Q);best=max(best,s+b);mx=max(mx,s)
  while P:
   if s+P.bit_count()+b<=best:return
   w=P&-P;P-=w;v=w.bit_length()-1;walk(P&A[v],Q&B[v],s+1)
 walk(end,end,0);R.append((i,maxcl(end),best))
print('cap pair distribution',Counter((a,b) for i,a,b in R));open('/tmp/a373-D6-mixedcap.txt','w').write('\n'.join(f'{i} {a} {b}' for i,a,b in R)+'\n')
