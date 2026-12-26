"""Check catalogue completeness, separately from path validity.
Never count an inactive base variant's bridge as already connected.
"""
from root_halo import *
from affine_containment import cv
from pathlib import Path
from collections import Counter

def read(f):return json.load(open(f))if Path(f).exists()else []
def main(n):
 B=json.load(open('base-nonstar-uniform.json'));active=[cv(T)for i,e in B[str(n)]for T,z in e[-1]if tuple(z)!=(1,)*5]
 def covered(s):return all_core(s)or any(match_template(s,T)for T in active)
 paths={cv(p[0])for typ in ('boundary-halo','boundary-halo-retry','last-boundary','corrected-boundary')for p in read(f'{typ}-attached-{n}.json')}
 S={cv(s)for s in read(f'boundary-unresolved-{n}.json')};assert paths<=S
 missing=S-paths;bad=[s for s in missing if not covered(s)];print(n,'boundary',len(S),'paths',len(paths),'active core/bridge',len(missing)-len(bad),'unresolved',len(bad),flush=True)
 if bad:json.dump(bad,open(f'boundary-real-unresolved-{n}.json','w'),separators=(',',':'))
 roots={U for s,_ in read('symbolic-retry-unresolved.json')for U in split_min(cv(s),17)if sum(l for a,l,P in U)>=17}
 path={cv(p[0])for typ in ('root-halo','root-halo-retry')for p in read(f'{typ}-attached-{n}.json')};amb={cv(p[0])for p in read(f'root-universal-ambiguity-{n}.json')};C=Counter();U=[]
 for s in roots:
  if s in path:C['whole path']+=1;continue
  if s in amb:C['whole ambiguous']+=1;continue
  if covered(s):C['active core/bridge']+=1;continue
  R=list(residue_split(s));F=[]
  for v in R:
   if v in path:C['residue path']+=1
   elif v in amb:C['residue ambiguous']+=1
   elif covered(v):C['residue active core/bridge']+=1
   else:F.append(v);C['residue unresolved']+=1
  if F:U.extend(F);C['unresolved root family']+=1
  else:C['fully split root']+=1
 print(n,'roots',len(roots),C,'unresolved distinct',len(set(U)),flush=True)
 if U:json.dump(sorted(set(U)),open(f'root-real-unresolved-{n}.json','w'),separators=(',',':'))
if __name__=='__main__':main(int(sys.argv[1]))
