"""Universal palette reroute for the last five (1,4,1,4,4) leaves.
Replace one selected arbitrary halo path, not a private reservation.
The displaced downstream helper is independently private and retains
its original color. Recheck the global palette after the patch.
"""
from final_collision_repair import *
from verify_halo_paths import edit

def paths():
 Z=(0,);P=(1,)
 R=((1,1,Z),(0,1,Z),(1,1,Z),(0,1,Z),(3,1,Z),(1,12,P))
 W=((3,1,Z),)+R[1:];X=W[:4]+((2,1,Z),)+W[5:];E=private_same(X);assert E is not None
 S=((1,13,P),(0,1,Z),(1,1,Z),(2,1,Z),(1,1,Z));H=((3,1,Z),(1,12,P))+S[1:];V=((3,1,Z),(0,1,Z),(1,11,P))+S[1:];F=private_same(V);assert F is not None
 for s,v,w,e in ((R,W,X,E),(S,H,V,F)):
  assert gap(s)==0 and not free(full(s));assert edit(s,v)and edit(v,w)and same(w,e)and gap(w)==gap(e)
  assert permitted(v)[0]and permitted(w)[0]and exact_audit(e)[0]and source_forall(*expand_base(e))
 return [R,R,W,X,E],[S,S,H,V,F]

def patch(n):
 A=json.load(open(f'merged-fullnohead-exception-attached-{n}.json'));j=414 if n==7 else 412;old=A[j];p,q=paths();assert cv(old[2][0])==p[0]
 oldnode=cv(old[2][2]);kept=cv(old[2][-1]);assert source_forall(*expand_base(kept))and exact_audit(kept)[0]
 # No other selected path may use the removed gap color. Audit all
 # actual intermediate and endpoint orbits in the relevant proofs.
 files=[(f'merged-fullnohead-exception-attached-{n}.json','merged'),(f'global-collision-verified-{n}.json','global')]
 for f,kind in files:
  for i,z in enumerate(json.load(open(f))):
   if kind=='merged'and i==j:continue
   seq=z[2]if kind=='merged'else z[1]
   for v in seq[2:]:
    V=cv(v)
    assert not(gap(V)==gap(oldnode)and may_collide(V,oldnode)),(f,i,V)
 A[j]=['special-replacement',n,p];A.append(['special-source',n,q]);json.dump(A,open(f'merged-repaired-exception-attached-{n}.json','w'),separators=(',',':'));json.dump(kept,open(f'special-kept-private-{n}.json','w'),separators=(',',':'))
 print(n,'verified universal replacement of row',j,'and appended special forced source; no old-color dependency in merged/global routes',flush=True)
if __name__=='__main__':
 for n in(7,5):patch(n)
