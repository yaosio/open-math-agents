"""Global projected five-coordinate master with mandatory four anchor words and edge-slope cuts."""
from global_projected_model import *
from four_anchor_theorem import A as ANCHOR_A,B0 as ANCHOR_B
from projected_edge_slope_master import append_model
import sys
def build4(kind):
 M=CNF(0);A=[M.var() for _ in range(243)];P=list(range(243));C,X=optional(F)
 W=[tuple(map(int,l)) for l in (ANCHOR_A if kind=='A' else ANCHOR_B)];pids=[ix[w[2:]] for w in W]
 for a,w in zip(pids,W):
  M.add(A[a]);C.add(X[a])
  for c in range(2):C.add(245+6*a+3*c+w[c])
 M.exact_groups([[a] for a in A],100)
 for i in P:
  M.atmost([A[j] for j in sorted(B[i])],9);M.add(-A[i],-M.count([A[j] for j in sorted(N[i])],5))
 for k,cap in [(1,38),(2,18)]:
  for cc in combinations(range(5),k):
   for vals in product(range(3),repeat=k):
    aa=[A[i] for i in P if all(F[i][j]==v for j,v in zip(cc,vals))]
    M.atmost(aa,cap)
    if k==1:M.add(M.count(aa,24))
 # No extra symmetry-breaking involving anchored axes.
 known=set()
 for f in ['/tmp/a373-connected-atlas-k6-cuts.json','/tmp/a373-connected-atlas-k7-cuts.json','/tmp/a373-connected-atlas-k8-cuts.json']:
  known.update(map(tuple,json.load(open(f))))
 for q in sorted(known):M.add(*[-A[x] for x in q if x not in pids])
 mf=Path(f'/tmp/a373-global-projected-four-{kind}-master.cnf');sf=Path(f'/tmp/a373-global-projected-four-{kind}-sign.cnf');M.dump(mf);C.dump(sf);print(kind,'anchors',pids,'master',M.n,len(M.C),'sign',C.n,len(C.C),flush=True)
 append_model(mf)
 json.dump(dict(pids=pids,words=W),open(f'/tmp/a373-global-projected-four-{kind}-anchors.json','w'))
if __name__=='__main__':build4(sys.argv[1])
