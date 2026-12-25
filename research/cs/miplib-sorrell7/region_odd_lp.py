"""Rational cover certificate using clique and odd-cycle rank inequalities."""
import time,numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix,csr_matrix
from scipy.sparse.csgraph import dijkstra
from region_clique_lp import bad,ids,cliques

def bound(W,limit=6):
 n=len(W);C=cliques(W);R=[1]*len(C);seen=set(C)
 edges=[(i,j)for i in range(n)for j in range(i)if bad(W[i],W[j])]
 ir=[];jc=[]
 for u,v in edges:
  for off in(0,n):ir.extend([u+off,v+off]);jc.extend([v+n-off,u+n-off])
 for round in range(limit+1):
  rows=[];cols=[]
  for j,c in enumerate(C):
   for i in ids(c):rows.append(i);cols.append(j)
  A=csc_matrix((np.ones(len(rows)),(rows,cols)),shape=(n,len(C)))
  r=linprog(np.array(R,dtype=float),A_ub=-A,b_ub=-np.ones(n),bounds=(0,None),method='highs')
  if not r.success:return n,None
  x=-r.ineqlin.marginals
  if round==limit:break
  val=[max(0.,1-x[u]-x[v])for u,v in edges for _ in range(4)]
  D,P=dijkstra(csr_matrix((val,(ir,jc)),shape=(2*n,2*n)),directed=True,indices=np.arange(n),return_predecessors=True)
  extra=[]
  for s in range(n):
   if D[s,s+n]>=1-1e-7:continue
   path=[s+n];v=s+n
   while v!=s:
    v=int(P[s,v])
    if v<0:break
    path.append(v)
   if v!=s:continue
   path=[v%n for v in reversed(path)]
   # Extract simple odd cycle from odd closed walk of nonnegative slack.
   while len(set(path[:-1]))<len(path)-1:
    pos={};found=False
    for j,v in enumerate(path[:-1]):
     if v in pos:
      i=pos[v];a=path[i:j+1];b=path[:i]+path[j:]
      path=a if (len(a)-1)%2 else b
      found=True;break
     pos[v]=j
    if not found:break
   L=path[:-1];k=len(L)
   if k<3 or k%2==0 or len(set(L))!=k:continue
   if not all(bad(W[L[i]],W[L[(i+1)%k]])for i in range(k)):continue
   c=sum(1<<i for i in L);alpha=k//2
   if c not in seen and x[L].sum()>alpha+1e-7:seen.add(c);extra.append((c,alpha))
  if not extra:break
  for c,a in extra:C.append(c);R.append(a)
 scale=1000000;weights=[max(0,int(np.ceil(float(x)*scale)))for x in r.x]
 cover=[0]*n
 for c,w in zip(C,weights):
  if w:
   for i in ids(c):cover[i]+=w
 for i,w in enumerate(cover):
  if w<scale:C.append(1<<i);R.append(1);weights.append(scale-w)
 assert len(C)==len(weights)==len(R)
 assert all(sum(w for c,w in zip(C,weights)if c>>i&1)>=scale for i in range(n))
 val=sum(a*w for a,w in zip(R,weights));return val//scale,(val,scale,C,weights,R)

if __name__=='__main__':
 import sys
 from pathlib import Path
 a=list(map(int,Path(sys.argv[1]).read_text().split()));n,t=a[:2];p=2+n
 for j in range(t):
  l,r,m=a[p:p+3];p+=3;W=a[p:p+l];p+=l+m
  st=time.monotonic();u,cert=bound(W);print('block',l,'known',r,'odd-cover upper',u,'LP',cert[0]/cert[1]if cert else None,'sec',time.monotonic()-st)
