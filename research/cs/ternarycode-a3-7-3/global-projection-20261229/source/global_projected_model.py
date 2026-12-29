"""Unrestricted 5-coordinate puncture master plus exact two-erased-coordinate coloring."""
from projection_union_search import *
from mixed_projection_core_hitting import optional
from mixed_projection_isometry import F as FF,M as ROOT,weights
import numpy as np
def build():
 P=list(range(243));C,X=optional(F);M=CNF(0);A=[M.var() for _ in P];assert A==X
 for a in [0,81]:M.add(A[a]);C.add(X[a])
 for col in range(2):C.add(2+243+6*0+3*col+0);C.add(2+243+6*81+3*col+1)
 M.exact_groups([[a] for a in A],100)
 for i in P:
  M.atmost([A[j] for j in sorted(B[i])],9);M.add(-A[i],-M.count([A[j] for j in sorted(N[i])],5))
 M.add(M.count([A[j] for j in sorted(N[0])],2))
 # Fix 1 or 2 projected coordinates; surviving full words occupy 6- or 5-trit subcodes.
 for k,cap in [(1,38),(2,18)]:
  for cc in combinations(range(5),k):
   for vals in product(range(3),repeat=k):
    aa=[A[i] for i in P if all(F[i][j]==v for j,v in zip(cc,vals))]
    M.atmost(aa,cap)
    if k==1:M.add(M.count(aa,24))
 # Each projected coordinate direction corresponds to a triple support in seven
 # trits including both erased positions; at least19 d3 pairs per support.
 for j in range(5):
  E=[]
  for i in P:
   for k in N[i]:
    if k<i or F[i][j]==F[k][j]:continue
    z=M.var();M.add(-z,A[i]);M.add(-z,A[k]);M.add(z,-A[i],-A[k]);E.append(z)
  M.add(M.count(E,19))
 # Color slices bound 38 and at least24 among 100; the subset sign solver must
 # not enforce the latter when proving positive-only local obstructions.
 for c in range(2):
  for t in range(3):
   aa=[2+243+6*i+3*c+t for i in P];C.atmost(aa,38)
 return M,C,A
def anchored_orbit(core):
 a=np.array(core,dtype=np.int16);P=set()
 for x in a:
  p0=FF[a];z=((p0-FF[x])%3)@weights
  for row in np.sort(ROOT[:,z],axis=1):P.add(tuple(map(int,row)))
 return P
if __name__=='__main__':
 M,C,A=build();print('base master',M.n,len(M.C),'sign',C.n,len(C.C),flush=True)
 cores=[]
 for fn in ['/tmp/a373-proj-union-4-benders-manifest.json','/tmp/a373-proj-union-4-target102-benders-manifest.json']:
  cores+= [r['core'] for r in json.load(open(fn)) if r['verified']]
 cores=sorted(set(tuple(sorted(q)) for q in cores),key=len)
 known=set();t=time.monotonic();record=[]
 for q in cores[:8]:
  S=anchored_orbit(q);new=S-known;known|=new
  print('core',len(q),'new',len(new),'total',len(known),flush=True);record.append(dict(core=q,new=len(new)))
 for q in sorted(known):M.add(*[-A[x] for x in q if x!=0])
 M.dump('/tmp/a373-global-projected-master.cnf');C.dump('/tmp/a373-global-projected-sign.cnf');Path('/tmp/a373-global-projected.slots').write_text(' '.join(map(str,A))+'\n');json.dump(record,open('/tmp/a373-global-projected-initial-manifest.json','w'),indent=2)
 print('final',M.n,len(M.C),'sign',C.n,len(C.C),'seconds',time.monotonic()-t,flush=True)
