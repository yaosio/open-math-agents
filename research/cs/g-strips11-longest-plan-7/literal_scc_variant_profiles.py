"""Count/emit exact literal SCC topologies with redistributed internal rule
budget, fixed sizes 6/3/5, one 3->5 inter-edge. Mark all symmetry orbits."""
from literal_core_topologies import topologies,build
from itertools import permutations
from functools import lru_cache
from pathlib import Path
import sys,time
def strong(n,E):
 R=[1<<i for i in range(n)]
 for a,b in E:R[a]|=1<<b
 for k in range(n):
  for i in range(n):
   if R[i]>>k&1:R[i]|=R[k]
 return all(x==(1<<n)-1 for x in R)
@lru_cache(None)
def comp(n,e):
 A=[]
 if e==n:
  E=[(i,(i+1)%n)for i in range(n)]
  return [(E,[tuple((i+s)%n for i in range(n))for s in range(n)])]
 for T in topologies(n,e-n):
  E,_=build(n,T)
  if not strong(n,E):continue
  es=set(E);G=[p for p in permutations(range(n))if {(p[a],p[b])for a,b in E}==es]
  A.append((E,G))
 return A
def rooted(A):
 for E,G in A:
  for v in range(len(G[0])):
   if v==min(p[v]for p in G):yield E,[p for p in G if p[v]==v],v
profiles=[tuple(map(int,sys.argv[1].split("-")))] if len(sys.argv)>1 else [(7,3,9),(9,3,7),(7,4,8),(8,4,7)]
t=time.monotonic()
for x,y,z in profiles:
 P,Q,R=comp(6,x),list(rooted(comp(3,y))),list(rooted(comp(5,z)))
 N=len(P)*len(Q)*len(R);print('profile',x,y,z,'components',len(P),len(Q),len(R),'topologies',N,'wall',time.monotonic()-t,flush=True)
 if len(sys.argv)>1 and sys.argv[1]==f'{x}-{y}-{z}':
  fn=f'literal-scc-{x}-{y}-{z}-n7.txt'
  with open(fn,'w')as f:
   print(7,N,file=f)
   for E,G in P:
    for F,H,u in Q:
     for K,J,v in R:
      es=E+[(a+6,b+6)for a,b in F]+[(a+9,b+9)for a,b in K]+[(6+u,9+v)]
      aut=[list(p)+list(range(6,14))for p in G if p!=tuple(range(6))]
      aut +=[list(range(6))+[6+a for a in p]+list(range(9,14)) for p in H if p!=tuple(range(3))]
      aut +=[list(range(9))+[9+a for a in p]for p in J if p!=tuple(range(5))]
      assert len(es)==20 and len(set(es))==20
      print(len(es),len(aut),file=f)
      for a,b in es:print(a,b,file=f)
      for p in aut:print(*p,file=f)
 print('done profile',x,y,z,'wall',time.monotonic()-t,flush=True)
