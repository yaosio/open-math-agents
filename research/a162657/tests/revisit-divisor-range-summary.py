from importlib.machinery import SourceFileLoader
from collections import Counter
import json,time,sys
s=SourceFileLoader('revisit','lts-2300-dec23/revisit-divisor-path.py').load_module()
counts=Counter();max_states=0;max_n=0;revisits=0;t=time.time()
lo,hi=map(int,sys.argv[1:]) if len(sys.argv)>1 else (10001,100000)
for n in range(lo,hi+1):
 r=s.find(n,2)
 counts[r['status']]+=1
 if r['status']!='witness':print(json.dumps(r),flush=True)
 else:
  if r['states']>max_states:max_states=r['states'];max_n=n
  revisits+=bool(r['revisits'])
 if n%10000==0 or n==hi:print(json.dumps(dict(progress=n,counts=counts,max_states=max_states,max_n=max_n,revisited=revisits,elapsed=time.time()-t)),flush=True)
