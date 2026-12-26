"""Independent closure check on a sparse terminal certificate.
Every possibly inflexible core or non-single-transfer vertex has all of
its one-coordinate-edit orbit neighbors in the covered subsystem.
No full word-space enumeration."""
import json,sys,time
from db_A_pair_gadget import decode
for path in sys.argv[1:]:
 st=time.perf_counter();d=json.load(open(path));n=d['n'];m=5**(n-1);F=lambda s:s%m*5+(s//m+1)%5
 Q={int(s)for s in d['core']['next']};allstates=set(Q);check=[]
 for s,z in d['ordinary']:
  if sum(abs(a-1)for a in z)>2:check.append(s)
  a=s
  while a not in allstates:
   allstates.add(a);a=F(a)
  assert a==s
 # At every core state, check all same-tail neighbors; entire core is F-stable.
 missing=[];tested=0
 for s in Q:
  for b in range(5):
   t=b*m+s%m;tested+=1
   if t not in allstates:missing.append((s,t))
 pows=[5**i for i in range(n)]
 for s in check:
  for p in pows:
   a=s//p%5
   for b in range(5):
    t=s+(b-a)*p;tested+=1
    if t not in allstates:missing.append((s,t))
 print(n,'covered',len(allstates),'nonstar ordinary',len(check),'tested boundary edges',tested,'missing',len(missing),missing[:10],'sec',round(time.perf_counter()-st,3),flush=True)
 assert not missing
