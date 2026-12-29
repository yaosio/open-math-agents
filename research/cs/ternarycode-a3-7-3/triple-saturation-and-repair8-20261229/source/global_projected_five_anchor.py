"""Mandatory five-word projected master, exact global degree and marked-coordinate constraints."""
from global_projected_model import *
from projected_edge_slope_master import append_model
from itertools import permutations
from projected_notriple_sign import lines5
from binary_count import binsum,ge,le
from direct_five_anchor import le_bits
import sys,json
def build(i):
 J=json.load(open('/tmp/a373-five-anchor-patterns.json'));W=[tuple(w) for w in J[i]['words']];assert not J[i]['triangle'];coord=max(range(1,7),key=lambda j:sum(w[j]!=0 for w in W));perm=[0,coord]+[j for j in range(1,7) if j!=coord];W=[tuple(w[j] for j in perm) for w in W]
 M=CNF(0);A=[M.var() for _ in range(243)];P=list(range(243));C,X=optional(F);pids=[ix[w[2:]] for w in W]
 for a,w in zip(pids,W):
  M.add(A[a]);C.add(X[a])
  for c in range(2):C.add(245+6*a+3*c+w[c])
 M.exact_groups([[a] for a in A],100)
 for j in P:
  M.atmost([A[k] for k in sorted(B[j])],9);M.add(-A[j],-M.count([A[k] for k in sorted(N[j])],5))
 M.add(M.count([A[j] for j,w in enumerate(F) if 1<=sum(x!=0 for x in w)<=3],16))
 for k,cap in [(1,38),(2,18),(3,6)]:
  for cc in combinations(range(5),k):
   for vals in product(range(3),repeat=k):
    aa=[A[j] for j in P if all(F[j][l]==v for l,v in zip(cc,vals))]
    M.atmost(aa,cap)
    if k==1:M.add(M.count(aa,24))
 known=set()
 for f in ['/tmp/a373-connected-atlas-k6-cuts.json','/tmp/a373-connected-atlas-k7-cuts.json','/tmp/a373-connected-atlas-k8-cuts.json']:
  known.update(map(tuple,json.load(open(f))))
 for q in sorted(known):M.add(*[-A[x] for x in q if x not in pids])
 L=lines5();Y=lambda i,k,v:245+6*i+3*k+v
 for q in L[1]:
  M.add(*[-A[j] for j in q]);C.add(*[-X[j] for j in q])
 for q in L[2]:
  for c in range(2):
   for a in range(3):
    for p in permutations(range(3)):
     C.add(*[-Y(j,c,a) for j in q],*[-Y(j,1-c,t) for j,t in zip(q,p)])
 for q in L[3]:
  for a,b in product(range(3),repeat=2):C.add(*[-Y(j,0,a) for j in q],*[-Y(j,1,b) for j in q])
 # Global necessary d3 degree and marked-coordinate maximum around fixed center.
 # Each actual word around center has degree3 iff projected weight plus erased nonzero count=3.
 H=[];degrees=[[] for _ in range(7)]
 for j,w in enumerate(F):
  k=sum(v!=0 for v in w)
  if not 1<=k<=3:continue
  for a,b in product(range(3),repeat=2):
   if k+int(a!=0)+int(b!=0)!=3:continue
   z=C.var();u=Y(j,0,a);v=Y(j,1,b);C.add(-z,u);C.add(-z,v);C.add(z,-u,-v);H.append(z)
   for l,x in enumerate((a,b)+w):
    if x:degrees[l].append(z)
 ge(C,binsum(C,H),16);DB=[binsum(C,q) for q in degrees];ge(C,DB[0],7)
 for q in DB[1:]:le_bits(C,q,DB[0])
 tag=f'five-{i}';mf=Path(f'/tmp/a373-global-projected-{tag}-master.cnf');sf=Path(f'/tmp/a373-global-projected-{tag}-sign.cnf');M.dump(mf);C.dump(sf);append_model(mf);json.dump(dict(pids=pids,words=W,perm=perm),open(f'/tmp/a373-global-projected-{tag}-anchors.json','w'))
 print(i,'anchors',pids,'master',M.n,len(M.C),'sign',C.n,len(C.C),'erased',perm[:2],flush=True)
if __name__=='__main__':build(int(sys.argv[1]))
