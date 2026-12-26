from final_collision_repair import *
from pathlib import Path
from collections import Counter
from verify_halo_paths import endpoint
# Every individual family in these JSON files, not merely accepted endpoints.
# Report any accepted normalized-private candidate whose base head carries a pump.
files=['nohead-canonical-symbolic-attached.json','nohead-symbolic-halo-attached.json','collision-source-exception-residue-private-attached.json','collision-source-exception-residue-attached.json']
for n in (5,7):
 files += [f'{k}-{n}.json'for k in ('boundary-halo-attached','root-halo-attached','boundary-halo-retry-attached','root-halo-retry-attached','last-boundary-attached','corrected-boundary-attached','merged-repaired-exception-attached','special-kept-private','promotion-attached','promotion-universal-path','global-collision-verified','final-candidates-verified')]
files += ['nohead-final-verified-7.json','tail-pair-attached-7.json','tail-pair-retry-attached-7.json','nohead-other-globally-verified-7.json','broad-conflict-verified-5.json','nohead-donor-verified-5.json']
def is_family(x):
 return isinstance(x,list) and bool(x) and all(isinstance(s,list)and len(s)==3 and isinstance(s[0],int)and isinstance(s[1],int)and isinstance(s[2],list)and all(isinstance(i,int)for i in s[2])for s in x)
def walk(x):
 if is_family(x):yield cv(x)
 elif isinstance(x,list):
  for y in x:yield from walk(y)
 @lru_cache(None)
 def unused():pass
C=Counter();B=[]
for f in files:
 if not Path(f).exists():continue
 for S in set(walk(json.load(open(f)))):
  if S[0][1]!=1 or not any(S[0][2]):continue
  if source_forall(*expand_base(S)):
   B.append((f,S));C[f]+=1
print('bad-head candidate families',len(B),C)
json.dump(B,open('agent-mixed-head-pump-candidates.json','w'))
