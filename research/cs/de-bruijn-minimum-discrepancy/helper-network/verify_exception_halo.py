"""Verify exceptional source paths, including the new permissive
ambiguity rule; optionally merge independently discovered palettes.
A conflict causes a path to be retained only as an unresolved candidate.
"""
from pigeonhole_sources import *
from verify_halo_paths import edit,endpoint
from pathlib import Path
from collections import Counter

def run(n):
 t=monotonic();P=Palette();B=json.load(open('base-nonstar-uniform.json'));I=defaultdict(list)
 for pair in B.values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     T=cv(T);I[signature(T)[0]].append(T)
 files=['nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json',f'boundary-halo-attached-{n}.json',f'root-halo-attached-{n}.json',f'boundary-halo-retry-attached-{n}.json',f'root-halo-retry-attached-{n}.json',f'last-boundary-attached-{n}.json',f'corrected-boundary-attached-{n}.json']
 for f in files:
  if not Path(f).exists():continue
  for H in json.load(open(f)):
   for v in H[1::2]if 'canonical' in f else H[1:-1]:assert P.add(cv(v))
 C=Counter();A=[];U=[]
 for f in (f'pigeonhole-nohead-attached-{n}.json',f'ambiguous-halo-attached-{n}.json'):
  if not Path(f).exists():continue
  L=json.load(open(f));is_pigeon='pigeonhole' in f
  for elem in L:
   kind,p=('pigeonhole',elem) if is_pigeon else elem
   s,T,*W=map(cv,p);assert same(s,T)and gap(s)==gap(T)==0 and not free(full(s))
   local=Palette();st=T;goodpath=True;used=0
   for V in W[:-1]:
    assert edit(st,V),p
    if not exact_audit(V)[0]:
     h=ambiguity(V);assert h is not None and len(h)==2 and gap(h[0])!=gap(h[1]);assert all(same(V,x)for x in h);assert all(source_forall(*expand_base(x))for x in h);used+=1
    assert not might_core(V) and not any(may_collide(V,T) for T in I[signature(V)[0]])
    if P.conflict(V)is not None or not local.add(V):goodpath=False
    st=V
   H=W[-1];assert same(st,H)and gap(st)==gap(H)
   assert (source_forall(*expand_base(H))and exact_audit(H)[0])or endpoint(H)
   if goodpath:
    for V in W[:-1]:assert P.add(V)
    A.append([kind,p]);C[kind,'verified']+=1;C[kind,'ambiguous edges']+=used
   else:U.append([kind,s]);C[kind,'palette conflict']+=1
  print(f,len(L),C,'sec',round(monotonic()-t,3),flush=True)
 json.dump(A,open(f'exception-halo-verified-{n}.json','w'),separators=(',',':'));json.dump(U,open(f'exception-halo-conflict-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':run(int(sys.argv[1]))
