"""Replay exact dual certificates without calling an LP optimizer."""
from shell_augment_lp_orbits import build,readw
import json,time
seeds={name:W for name,W,d in readw()};J=json.load(open('/tmp/a373-shell-augment-lp-orbits-manifest.json'));t=time.monotonic()
for r in J:
 W=seeds[r['seed']];A,b,c,rows=build(W,r['center']);p=r['certificate'];scale=p['scale'];coef=[0]*len(c);U=0
 for i,v in p['y']:
  assert v<=0;U+=v*b[i]
  for k,x in rows[i].items():coef[k]+=v*x
 upper=dict(p['upper']);assert all(v<=0 for v in upper.values())
 for i,x in enumerate(c):assert coef[i]+upper.get(i,0)<=scale*x
 U+=sum(upper.values());assert -U<scale,(-U,scale)
print('verified',len(J),'exact dual certificates, no optimizer, seconds',time.monotonic()-t)
