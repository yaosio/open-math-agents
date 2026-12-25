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
sizes=tuple(map(int,sys.argv[1].split('-')));edges=tuple(map(int,sys.argv[2].split('-')))
u,v,w=sizes;x,y,z=edges
assert u+v+w==14 and x+y+z==19
t=time.monotonic()
P,Q,R=comp(u,x),list(rooted(comp(v,y))),list(rooted(comp(w,z)))
N=len(P)*len(Q)*len(R)
print('sizes',sizes,'edge counts',edges,'components',len(P),len(Q),len(R),'topologies',N,'wall',time.monotonic()-t,flush=True)
if N>1000000:raise SystemExit('count-only: too many templates')
fn='literal-scc-'+sys.argv[1]+'-'+sys.argv[2]+'-n7.txt'
with open(fn,'w')as f:
 f.write(f'7 {N}\n')
 for E,G in P:
  for F,H,a0 in Q:
   for K,J,b0 in R:
    es=E+[(a+u,b+u)for a,b in F]+[(a+u+v,b+u+v)for a,b in K]+[(u+a0,u+v+b0)]
    aut=[list(p)+list(range(u,14))for p in G if p!=tuple(range(u))]
    aut +=[list(range(u))+[u+a for a in p]+list(range(u+v,14))for p in H if p!=tuple(range(v))]
    aut +=[list(range(u+v))+[u+v+a for a in p]for p in J if p!=tuple(range(w))]
    # Canonicalization requires whole product group, not just generators.
    aut=[list(g)+[u+a for a in h]+[u+v+b for b in j] for g in G for h in H for j in J if g!=tuple(range(u))or h!=tuple(range(v))or j!=tuple(range(w))]
    f.write(f'{len(es)} {len(aut)}\n')
    for a,b in es:f.write(f'{a} {b}\n')
    for p in aut:f.write(' '.join(map(str,p))+'\n')
print('done wall',time.monotonic()-t)
