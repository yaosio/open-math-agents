# Exact row norm check for square-determinant excess graphs.
# Compress each automorphism twin class into its possible sign sums.
import sympy as sp
from itertools import combinations
from math import isqrt
from collections import Counter
from pathlib import Path
import sys,time
def parse(g):
 n=ord(g[0])-63;adj=[set()for _ in range(21)];k=0
 for j in range(1,n):
  for i in range(j):
   if (ord(g[1+k//6])-63)>>(5-k%6)&1:adj[i].add(j);adj[j].add(i)
   k+=1
 return adj
def test(T,g):
 adj=parse(g);M=sp.Matrix(21,21,lambda i,j:20 if i==j else 1 if j in adj[i] else -1);D=int(M.det(method='domain-ge'))
 if D<=0:return 'nonpositive determinant',D
 if isqrt(D)**2!=D:return 'nonsquare',None
 A=M.inv(method='DM')*D;assert all(x.q==1 for x in A);A=[[int(A[i,j])for j in range(21)]for i in range(21)]
 groups=[]
 for i in range(21):
  for G in groups:
   j=G[0]
   if adj[i]-{j}==adj[j]-{i}:G.append(i);break
  else:groups.append([i])
 # independent check all group permutations preserve A structure
 for G in groups:
  for i,j in combinations(G,2):
   assert A[i][i]==A[j][j] and all(A[i][k]==A[j][k]for k in range(21)if k not in (i,j))
 cnt=[]
 for z,G in enumerate(groups):
  sizes=[len(g)-(j==z)for j,g in enumerate(groups)];vals=[];di=0;target=2*((T-len(adj[G[0]]))%2)
  for j,g in enumerate(groups):
   di+=A[g[0]][g[0]]*sizes[j]
   if len(g)>1:di-=A[g[0]][g[1]]*sizes[j]
  def dfs(sums,total,v):
   j=len(sums)
   if j==len(groups):
    if total==target and v==D:vals.append(tuple(sums))
    return
   rem=sum(sizes[j+1:]);g=groups[j];x=sizes[j];diag=A[g[0]][g[1]]if len(g)>1 else 0
   for y in range(-x,x+1,2):
    if abs(target-total-y)>rem:continue
    c=diag*y*y+2*y*sum(A[g[0]][groups[l][0]]*u for l,u in enumerate(sums))
    dfs(sums+[y],total+y,v+c)
  dfs([],0,di);cnt.append(len(vals))
  if not vals:return 'noRow',{'groups':list(map(len,groups)),'failure':z,'priorCounts':cnt}
 return 'rowsPossible',{'groups':list(map(len,groups)),'counts':cnt}
if __name__=='__main__':
 for f in sys.argv[1:]:
  for line in Path(f).read_text().splitlines():
   if not line.startswith('MODPASS'):continue
   _,T,g=line.split();T=int(T);start=time.time()
   print(T,g,test(T,g),'seconds',round(time.time()-start,3),flush=True)
