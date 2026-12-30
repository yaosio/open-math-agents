"""Necessary local sphere capacity in any prefix projection.
Center t tails have disjoint radius-one balls in length 7-k.
All immediate prefix-neighbor tails are distinct and avoid those balls.
Consequently sum of k parent occupancies <= 3^(7-k)+(k-(1+2(7-k)))*t.
For k=5 cap9 always. For k=4 cap18 when t=3 (high-value subset).
Include full3 tail compatibility path cuts in k4 projection.
"""
import sys,json,itertools as I
from cnf_counter import CNF
m=json.load(open(sys.argv[1]));C=CNF(m['nv'])
O={(tuple(T),tuple(y)):u for T,y,u in m['occ']}
def parents(T,y):
 return [O[T[:i]+T[i+1:],y[:i]+y[i+1:]] for i in range(len(T))]
# 5-prefix: 5 parent 4-cells, each <=3. Sum<=9.
P5=[v for v in I.product(range(4),repeat=5) if sum(v)==10]
assert len(P5)==101
for T in I.combinations(range(7),5):
 for y in I.product(range(3),repeat=5):
  V=parents(T,y)
  for p in P5:C.add(*[-v[k-1] for v,k in zip(V,p) if k])
print('unconditional five-prefix sphere clauses',len(C.C)-1,flush=True)
# 4-prefix full3: parents >=3, sum(parent-3)<=6.
P4=[v for v in I.product(range(6),repeat=4) if sum(v)==7]
assert len(P4)==104
for T in I.combinations(range(7),4):
 for y in I.product(range(3),repeat=4):
  u=O[T,y];V=parents(T,y)
  for p in P4:C.add(-u[2],*[-v[k+2] for v,k in zip(V,p) if k])
print('full-four prefix shell clauses',35*81*len(P4),flush=True)
# All 36 three-word tail codes length3,d>=3 are repetitions of three
# permutations. Adjacent prefix fibers have pairwise tail d>=2; compatibility
# graph is 12 disjoint triangles. Prefix-distance <=2 requires distinct
# tail sets. Thus a simple path of three edges forces equal first/last
# tail sets: endpoints of such an occupied path must have distance>=3.
perms=list(I.permutations(range(3)));A=[tuple((i,p[i],q[i]) for i in range(3)) for p,q in I.product(perms,repeat=2)]
D=lambda x,y:sum(a!=b for a,b in zip(x,y))
adj=[{j for j,B in enumerate(A) if all(D(u,v)>=2 for u in V for v in B)} for V in A]
assert len(A)==36 and all(len(z)==2 for z in adj)
assert all(adj[j]==({i}|(adj[i]-{j})) for i,z in enumerate(adj) for j in z)
P=list(I.product(range(3),repeat=4));N=[[j for j,y in enumerate(P) if D(x,y)==1] for x in P];bad=set()
for a in range(81):
 for b in N[a]:
  for c in N[b]:
   if c==a:continue
   for e in N[c]:
    if e in (a,b) or D(P[a],P[e])>=3:continue
    bad.add(tuple(sorted((a,b,c,e))))
assert len(bad)==4374
for T in I.combinations(range(7),4):
 U=[O[T,y][2] for y in P]
 for q in sorted(bad):C.add(*[-U[i] for i in q])
print('full-four path clauses',35*len(bad),flush=True)
C.dump(sys.argv[2]);json.dump(dict(nv=C.n,nc=len(C.C)),open(sys.argv[2]+'.meta','w'))
