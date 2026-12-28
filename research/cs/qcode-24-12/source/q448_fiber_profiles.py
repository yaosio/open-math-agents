#!/usr/bin/env python3
from q448_spectra import *
import json
out=[]
for i,(T,off) in enumerate(cases):
 for a in sorted(spectra(T,True)):
  n=[]
  for z in range(64):
   u=z&7;v=z>>3
   q=20+2*sum(sg(u,x)*sg(v,y) for x,y in T)+sum((c-8)*sg(u,x)*sg(v,y) for c,(x,y) in zip(a,W))
   assert q%16==0;n.append(q//16-3*(z==0))
  assert all(0<=x<=2 for x in n) and n[0]==1
  print(i,Counter(n),sum(n),flush=True)
  out.append({'case':i,'T':T,'offsets':off,'a':a,'n':n})
open('/tmp/q448-fiber-profiles.json','w').write(json.dumps(out))
