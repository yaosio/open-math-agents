"""Deadline-constrained reachability and alternating capacity upper bound.
For each future vertex u, its existing distance F(u) is a deadline:
an extension graph can only reduce the distance. All new prefix vertices
must have shortest distance equal to their position. A BFS in the allowed
supergraph respecting deadlines gives a superset of possible continuation
vertices. A shortest feasible arrival is optimal: later arrivals cannot
improve any deadline. Relax path order to a unit-job deadline scheduling
problem for each parity separately, with slots t+1,t+3,... and t+2,t+4,...
Earliest-deadline-first skipping expired jobs gives maximal scheduled counts.
If capacities are C_odd and C_even, continuation length <=
min(2*C_odd, 2*C_even+1), independently of the SCC bound.
"""
import random,collections
from rank_sat import BASE,bfs
from cube_path_pruning import path_from,reverse_dist
def bound(n,A,x):
 N=1<<n;F,_,_=bfs(n,A);t=F[x];R=reverse_dist(n,A,x);bad=[0]*(2*n)
 for u,f in F.items():
  for i in range(n):
   v=u^(1<<i);r=R.get(v)
   if r is not None and f+1+r<t:bad[2*i+(v>>i&1)]|=1<<u
 T=[sum(1<<s for s in range(N)if(s>>(p//2)&1)==p%2)for p in range(2*n)]
 M=[0]*(2*n)
 for p in range(2*n):
  for e in range(2*n):
   if p!=e and not(T[p]&T[e^1]&bad[e]):M[e]|=T[p]&T[e^1]
 def reach(deadlines):
  S={x:t};q=[x]
  for u in q:
   for j in range(n):
    v=u^(1<<j);e=2*j+(v>>j&1)
    if v not in S and (M[e]>>u&1) and F.get(v,999)>t and (not deadlines or S[u]+1<=F.get(v,999)):
     S[v]=S[u]+1;q.append(v)
  return S
 R0=reach(False);R1=reach(True);cap=[0,0]
 for p in range(2):
  slot=t+2-p
  for d in sorted(F.get(v,999)for v in R1 if v!=x and (v^x).bit_count()%2==p):
   if d>=slot:cap[p]+=1;slot+=2
 return t+len(R0)-1,t+len(R1)-1,t+min(2*cap[1],2*cap[0]+1)
if __name__=='__main__':
 A=set()
 for i,(u,v,p,e)in enumerate(path_from(BASE,7)):
  A.add((p,e));b=bound(7,A,v);assert b[-1]>=50
  if i%5==4 or i>=45:print(i+1,*b)
 rng=random.Random(831);num=trim=slots=0
 for n in range(3,8):
  for q in range(80):
   allA={(p,e)for p in range(2*n)for e in range(2*n)if p!=e and rng.random()<rng.uniform(.03,.3)}
   A=set();path=path_from(allA,n)
   for u,v,p,e in path:
    A.add((p,e));b=bound(n,A,v);assert b[-1]>=len(path) and b[0]>=b[1]>=b[2]
    num+=1;trim+=b[1]<b[0];slots+=b[2]<b[1]
 print('controls',num,'deadline reach cuts',trim,'extra alternating capacities',slots)
