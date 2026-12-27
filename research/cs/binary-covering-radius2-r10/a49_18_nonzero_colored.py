from a49_rect_colored_planes import solve
from collections import Counter
import json,time
R=json.load(open('a49-18-nonzero-moment-survivors.json'));out={};start=time.monotonic()
for s,H in reversed(list(R.items())):
 st=Counter();surv=[]
 for i,h in enumerate(H):
  if sum((i+1)**2*c for i,c in enumerate(h))<98:continue
  status,n,w=solve(h,limit=20000);st[status]+=1;st['nodes']+=n
  if status!='UNSAT':surv.append({'h':h,'status':status,'example':w})
 print(s,st,'sec',time.monotonic()-start,flush=True);out[s]=surv
 json.dump(out,open('a49-18-nonzero-colored-survivors.json','w'))
