"""General discrepancy-n prefix boxes, normalized at a pure 0 run.
A necessary condition on d_ab=-min(c_a-c_b) is d_ab+d_ba=n
and directed triangle inequality. For n=3 every 1/2 tournament on
nonzero symbols satisfies triangle constraints after setting d_0a=0.
Search distinct metric boxes using compact balance-state graph and
one labelled arc per n-word. Positive certificates verified exactly.
"""
import ordered_tokens as O
from itertools import product
from random import Random
from collections import defaultdict
import time,json,sys

def matrix(k,n,kind,seed=0):
 d=[[0]*k for _ in range(k)];R=Random(seed)
 for i in range(1,k):d[i][0]=n
 q=k-1
 for i in range(1,k):
  for j in range(i+1,k):
   if kind=='ordered':a=0
   elif kind=='cyclic':a=n//2 if (j-i)%q<=q//2 else n-n//2
   elif kind=='transitive':a=n//2
   elif kind=='random':a=n//2 if R.randrange(2)else n-n//2
   elif kind=='mixed':a=R.randrange(n+1)
   else:raise ValueError(kind)
   d[i][j]=a;d[j][i]=n-a
 assert all(d[i][j]+d[j][i]==n for i in range(k)for j in range(i+1,k))
 return d

def box_arcs(k,n):
 d=D;t=time.monotonic();states=[]
 def visit(x):
  i=len(x)
  if i==k:states.append(tuple(x));return
  for b in range(n+1):
   if all(-d[j][i]<=b-a<=n-d[j][i]for j,a in enumerate(x)):visit(x+[b])
 visit([0]);state_set=set(states);T={}
 for x in states:
  P=[]
  for i in range(k):
   y=(0,)+tuple(a+1 for a in x[1:])if i==0 else x[:i]+(x[i]-1,)+x[i+1:]
   if y in state_set:P.append((i,y))
  T[x]=P
 V={};E=[];L=defaultdict(list)
 def vid(x):
  if x not in V:V[x]=len(V)
  return V[x]
 def walk(x,w):
  if len(w)==n-1:
   for a,y in T[x]:
    ww=w+(a,);u=vid((x,w));v=vid((y,ww[1:]));L[ww].append(len(E));E.append((u,v,ww))
  else:
   for a,y in T[x]:walk(y,w+(a,))
 for x in states:walk(x,())
 assert len(E)==len(set(E)) # distinct initial state recovered from prefix
 print('box states',len(states),'of',(n+1)**(k-1),'graph build',round(time.monotonic()-t,3),flush=True)
 if len(L)!=k**n:print('box missing labels',k**n-len(L),flush=True)
 return V,E,[L[w]for w in product(range(k),repeat=n)]
if __name__=='__main__':
 k,n=int(sys.argv[1]),int(sys.argv[2]);kind=sys.argv[3];seed=int(sys.argv[4]);D=matrix(k,n,kind,seed);print('metric',kind,seed,D,flush=True)
 O.arcs=box_arcs
 # Check existence of label arcs and root before MILP.
 O.solve(k,n,float(sys.argv[5]),True)
