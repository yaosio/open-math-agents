"""Attach exceptional uniform sources by reusing a certified coloured
orbit, rather than discovering a new path. Each successful entry records
one fixed-coordinate edit plus an exact affine inclusion witness.
No new star colors are imposed on the palette.
"""
from affine_containment import Inclusion,cv,contains
from affine_orbit_conflict import gap,signature
from exception_canonical_symbolic import edit_neighbors,expand_base,split_min,coalesce
from symbolic_core_catalogue import all_core
from collections import Counter
from symbolic_halo_paths import terminal
from boundary_halo import orientations
import json,time,sys

def load_index():
 I=Inclusion()
 for f in ('nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json'):
  for H in json.load(open(f)):
   for s in (H[1::2] if 'canonical' in f else H[1:-1]):I.add(cv(s),True)
 return I

def sources(S):
 yield S
 for V in orientations(S):
  if gap(V)==0:yield coalesce(V)

def search(S,I):
 seen=set()
 for T in sources(S):
  if T in seen:continue
  seen.add(T)
  for V in edit_neighbors(T):
   H=I.find(V,True)
   if H is not None:return [S,T,V,H]
 return None

def main(f):
 I=load_index();A=[];U=[];C=Counter();t=time.monotonic()
 S={cv(s)for s in json.load(open(f))}
 print('start',f,len(S),flush=True)
 for j,s in enumerate(sorted(S,key=lambda x:(len(x[0][2]),sum(l for a,l,P in x),x))):
  if all_core(s):C['core']+=1;continue
  r=search(s,I)
  if r is None:U.append(s);C['unresolved']+=1
  else:A.append(r);C['proved']+=1
  if j%50==0:print(j,C,'sec',round(time.monotonic()-t,3),flush=True)
 print('REUSE',C,round(time.monotonic()-t,3),flush=True)
 json.dump(A,open(f.replace('unresolved','contact-reuse-attached'),'w'),separators=(',',':'));json.dump(U,open(f.replace('unresolved','contact-reuse-unresolved'),'w'),separators=(',',':'))
if __name__=='__main__':main(sys.argv[1])
