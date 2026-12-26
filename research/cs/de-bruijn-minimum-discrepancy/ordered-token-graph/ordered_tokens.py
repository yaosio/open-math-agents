"""Alternative H4 attack: a totally ordered prefix-count box.
Let x_i=c_i-c_(i+1) for i<k-1, x_(k-1)=n-(c_0-c_(k-1)).
The x_i are n indistinguishable tokens on a directed k-cycle.
Appending symbol i moves a token from gap i-1 to gap i. All
prefix pair-count differences stay in an interval of width n.
Choose exactly one state-graph edge per n-letter word; balanced
connected selected edges give a de Bruijn Euler cycle. This is a
restricted construction class, NOT an equivalence to all optimal words.
A positive witness is checked independently; floating MILP failure
is not an exact universal negative certificate.
"""
from itertools import product
from collections import defaultdict,Counter
from math import comb
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
import time,json,sys

def compositions(n,k):
 if k==1:yield (n,);return
 for i in range(n+1):
  for a in compositions(n-i,k-1):yield (i,)+a

def min_tokens(w,k):
 need=[0]*k;delta=[0]*k
 for a in w:
  b=(a-1)%k;delta[b]-=1;need[b]=max(need[b],-delta[b]);delta[a]+=1
 return tuple(need)
def arcs(k,n):
 V={};E=[];L=[]
 def vid(x):
  if x not in V:V[x]=len(V)
  return V[x]
 for w in product(range(k),repeat=n):
  req=min_tokens(w,k);spare=n-sum(req);assert spare>=0;I=[]
  for extra in compositions(spare,k):
   x=[a+b for a,b in zip(req,extra)]
   for a in w[:-1]:
    b=(a-1)%k;assert x[b]>0;x[b]-=1;x[a]+=1
   u=vid((tuple(x),w[:-1]));a=w[-1];b=(a-1)%k;assert x[b]>0;x[b]-=1;x[a]+=1;v=vid((tuple(x),w[1:]));I.append(len(E));E.append((u,v,w))
  L.append(I)
 return V,E,L

def verify(w,k,n):
 assert len(w)==k**n and len({tuple((w+w[:n-1])[i:i+n])for i in range(len(w))})==len(w)
 c=[0]*k;lo={};hi={}
 for a in w:
  c[a]+=1
  for i in range(k):
   for j in range(i+1,k):
    d=c[i]-c[j];lo[i,j]=min(lo.get((i,j),0),d);hi[i,j]=max(hi.get((i,j),0),d)
 assert len(set(c))==1;D=max(hi[p]-lo[p]for p in hi);assert D==n;return D

def solve(k,n,timeout,connected):
 t=time.monotonic();V,E,L=arcs(k,n);m=len(E);v=len(V);N=k**n;root=E[L[0][0]][0]
 print('k',k,'n',n,'token states',comb(n+k-1,n),'vertices',v,'arcs',m,'labels',N,'singleton',sum(len(i)==1 for i in L),'build',round(time.monotonic()-t,3),flush=True)
 rows=[];cols=[];data=[];lo=[];hi=[]
 def row(terms,a,b):
  i=len(lo);lo.append(a);hi.append(b)
  for j,x in terms:
   if x:rows.append(i);cols.append(j);data.append(x)
 incoming=defaultdict(list);outgoing=defaultdict(list)
 for i,(u,w,_)in enumerate(E):outgoing[u].append(i);incoming[w].append(i)
 for I in L:row(((i,1)for i in I),1,1)
 for vtx in range(v):row([(i,1)for i in incoming[vtx]]+[(i,-1)for i in outgoing[vtx]],0,0)
 if connected:
  # Each USED vertex must receive one unit for every selected
  # incoming edge. Use edge multiplicity rather than extra active bits.
  # Supply N minus root's own incoming edge count at the fixed root.
  for i in range(m):row(((m+i,1),(i,-N)),-np.inf,0)
  for vtx in range(v):
   terms=[(m+i,1)for i in incoming[vtx]]+[(m+i,-1)for i in outgoing[vtx]]+[(i,-1)for i in incoming[vtx]]
   rhs=-N if vtx==root else 0;row(terms,rhs,rhs)
 d=m*(2 if connected else 1);A=coo_matrix((data,(rows,cols)),shape=(len(lo),d)).tocsc();c=np.zeros(d);integrality=np.zeros(d,dtype=int);integrality[:m]=1
 ub=np.full(d,N,dtype=float);ub[:m]=1
 print('MILP variables',d,'rows',len(lo),'nonzeros',A.nnz,flush=True)
 r=milp(c,integrality=integrality,bounds=Bounds(np.zeros(d),ub),constraints=LinearConstraint(A,np.array(lo),np.array(hi)),options={'time_limit':timeout,'disp':False})
 print('status',r.status,r.message,'wall',round(time.monotonic()-t,3),flush=True)
 if r.x is None:return
 sel=[i for i in range(m)if r.x[i]>.5];assert len(sel)==N and all(sum(i in set(sel)for i in I)==1 for I in L)
 adj=defaultdict(list);balance=Counter()
 for i in sel:
  u,vv,w=E[i];adj[u].append((vv,w[-1]));balance[u]+=1;balance[vv]-=1
 assert all(x==0 for x in balance.values())
 stack=[(root,None)];tour=[]
 while stack:
  u,a=stack[-1]
  if adj[u]:stack.append(adj[u].pop())
  else:tour.append(stack.pop()[1])
 w=tuple(x for x in reversed(tour)if x is not None);print('root Euler component',len(w),'of',N,flush=True)
 if len(w)==N:
  print('independent word discrepancy',verify(w,k,n),flush=True);json.dump(list(w),open(f'ordered-{k}-{n}.json','w'))
if __name__=='__main__':solve(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),bool(int(sys.argv[4])))
