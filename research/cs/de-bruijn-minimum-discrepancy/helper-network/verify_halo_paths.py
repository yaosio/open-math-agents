"""Independent replay of every symbolic halo contact and the color
palette. Starting roots are conditional on being required; all new
vertices are fully checked. Boundary starts may choose their color.
"""
from affine_containment import cv
from affine_orbit_conflict import signature,gap,merged,Palette,may_collide
from verify_force_to_private import same
from symbolic_attach_sorted import expand_base,source_forall,rich_forall
from symbolic_pump_multi import audit
from canonical_U_symbolic import canon_ok,full
from weak_hub_test import good
from symbolic_core_catalogue import might_core
from collections import defaultdict
import json,time,sys

def edit(T,V):
 w,P=expand_base(T);v,Q=expand_base(V)
 if len(w)!=len(v):return False
 J=[i for i,(a,b)in enumerate(zip(w,v))if a!=b]
 if len(J)!=1:return False
 i=J[0]
 # Restore the old letter and compare the affine run coefficients.
 return not any(Q[i]) and merged(tuple((a,1,p)for a,p in zip(w,Q)))==merged(T)
def endpoint(H):
 w,P=expand_base(H)
 if source_forall(w,P)and rich_forall(w,P)and audit(H)[0]:return True
 return good(w) and canon_ok(tuple((a,1,p)for a,p in zip(w,P)))

def main(n):
 start=time.monotonic();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 # Original boundary solver blocked both base-variant bridges.
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 P=Palette();count=0
 for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json'):
  for H in json.load(open(f)):
   for s in (H[1::2]if 'canonical' in f else H[1:-1]):assert P.add(cv(s))
 specs=[('boundary',f'boundary-halo-attached-{n}.json',True),('root',f'root-halo-attached-{n}.json',False),('boundary retry',f'boundary-halo-retry-attached-{n}.json',True),('root retry',f'root-halo-retry-attached-{n}.json',True),('last boundary',f'last-boundary-attached-{n}.json',True),('corrected boundary',f'corrected-boundary-attached-{n}.json',True)]
 from pathlib import Path
 for typ,f,rotate in specs:
  if not Path(f).exists():continue
  L=json.load(open(f));t=time.monotonic()
  for j,p in enumerate(L):
   S,*W=map(cv,p)
   if rotate:
    assert same(S,W[0]);assert typ!='root retry' or gap(S)==gap(W[0]);S=W.pop(0);assert audit(S)[0]and P.add(S)
   for V in W[:-1]:
    assert edit(S,V),(typ,j,S,V)
    assert audit(V)[0] and P.add(V),(typ,j,V)
    assert not might_core(V)and not any(may_collide(V,T)for T in I[signature(V)[0]]),(typ,j,V)
    S=V;count+=1
   H=W[-1]
   assert same(S,H)and gap(S)==gap(H)and endpoint(H),(typ,j,S,H)
  print(n,typ,len(L),'verified paths',round(time.monotonic()-t,3),'seconds',flush=True)
 print(n,count,'symbolic edit contacts replayed',round(time.monotonic()-start,3),'sec',flush=True)
if __name__=='__main__':main(int(sys.argv[1]))
