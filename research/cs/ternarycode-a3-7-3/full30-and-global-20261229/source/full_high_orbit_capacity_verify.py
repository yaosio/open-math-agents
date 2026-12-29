"""Independent bound replay only on canonical rejected orbits (no expensive literal search)."""
from full_high_extra_screen_precomputed import bounds
from pathlib import Path
import time,sys,json
t=int(sys.argv[1]);n=0;bad=[];start=time.monotonic()
for l in open(f'/tmp/a373-full{t}-orbit-capacity-rejected.txt'):
 a,b,c,w=map(int,l.split());Q={i for i in range(81) if (a,b,c)[i//27]>>(i%27)&1};u,_=bounds(Q,t)
 if u>=99-3*t:bad.append(l.strip())
 n+=1
 if n%10000==0:print('checked',n,'unresolved',len(bad),'elapsed',time.monotonic()-start,flush=True)
print('total',n,'unresolved',len(bad),'elapsed',time.monotonic()-start,flush=True);json.dump(bad,open(f'/tmp/a373-full{t}-orbit-capacity-unresolved.json','w'))
