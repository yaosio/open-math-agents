from pathlib import Path
import sys,time,json
import dbbox_sat
for path in sorted(Path('.').glob('dbflow-3-6-levels*1.in'),key=lambda p:int(p.open().readline().split()[1])):
 with path.open() as f:
  V,E,L=map(int,f.readline().split());edges=[tuple(map(int,l.split()))for l in f]
 dbbox_sat.graph=lambda k,n,T:([None]*V,edges)
 st=time.perf_counter()
 w,r,*stats=dbbox_sat.sat(6,3,None,20000)
 print(path.name,r,stats,'sec',round(time.perf_counter()-st,3),flush=True)
 if w:
  json.dump(w,open('dbflow-poset-word.json','w'));break
