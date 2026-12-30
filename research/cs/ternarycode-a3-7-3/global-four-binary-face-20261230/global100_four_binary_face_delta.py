"""Exact mixed (2 binary, 3 ternary) 4-prefix face catalogue.
A face of four length3 fibers has maximum9 total words. Equality must
have >=2 full fibers; 3,2,2,2 impossible. If total>=9 some size3 fiber
exists, normalize it to repetition code and enumerate all other tail cliques.
"""
import sys,json,itertools as I
from collections import Counter
from cnf_counter import CNF
P=list(I.product(range(3),repeat=3));D=lambda x,y:sum(a!=b for a,b in zip(x,y))
R=((0,0,0),(1,1,1),(2,2,2));Q=[x for x in P if all(D(x,r)>=2 for r in R)]
def codes(V):
 return [U for t in range(4) for U in I.combinations(V,t) if all(D(a,b)>=3 for a,b in I.combinations(U,2))]
Z=codes(Q);H=Counter();maxv=0
for A in Z:
 for B in Z:
  if set(A)&set(B):continue
  V=[p for p in P if p not in R and all(D(p,q)>=2 for q in A+B)]
  for U in codes(V):
   h=3+len(A)+len(B)+len(U);maxv=max(maxv,h)
   if h==9:H[len(A),len(B),len(U)]+=1
assert maxv==9 and sum(H.values())==42
assert set(tuple(sorted((3,)+x)) for x in H)=={(0,3,3,3),(1,2,3,3)}
print('rooted exact max',maxv,'equality profiles',sorted(H.items()),flush=True)
m=json.load(open(sys.argv[1]));C=CNF(m['nv']);O={(tuple(T),tuple(y)):u for T,y,u in m['occ']}
bad=[p for p in I.product(range(1,4),repeat=4) if sum(p)==10]
bad+=list(set(I.permutations((3,2,2,2))))
assert len(bad)==14
for T in I.combinations(range(7),4):
 for i,j in I.combinations(range(4),2):
  K=[k for k in range(4) if k not in (i,j)]
  for fixed in I.product(range(3),repeat=2):
   for ex in I.product(range(3),repeat=2):
    G=[]
    for a,b in I.product(range(3),repeat=2):
     if a==ex[0] or b==ex[1]:continue
     y=[0]*4;y[i]=a;y[j]=b
     for k,v in zip(K,fixed):y[k]=v
     G.append(O[T,tuple(y)])
    assert len(G)==4
    for p in bad:C.add(*[-u[k-1] for u,k in zip(G,p)])
print('global mixed face clauses',len(C.C)-1,flush=True)
C.dump(sys.argv[2]);json.dump(dict(nv=C.n,nc=len(C.C)),open(sys.argv[2]+'.meta','w'))
