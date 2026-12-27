from a50_t12_rank9_joins import *
from itertools import combinations
import json
groups=set()
for c in compositions(12,4):
 wh=[sum(c[i] for i in range(1,4) if (i&j).bit_count()%2) for j in range(1,4)]
 if min(wh)>=4 and not any(x%2 for x in wh):groups.add((c[0],tuple(sorted([x for x in c[1:] if x],reverse=True))))
if __name__=='__main__':
 import sys
 dmax=int(sys.argv[1]);surv=[];certs=[]
 for z,gs in sorted(groups):
  bl=[];i=0
  for s in (z,)+gs:bl.append(list(range(i,i+s)));i+=s
  ed=[1<<i for i in bl[0]]+[(1<<b[0])|(1<<a) for b in bl[1:] for a in b[1:]]
  all_ed=[1<<i for i in bl[0]]+[(1<<a)|(1<<b) for bb in bl[1:] for a,b in combinations(bb,2)]
  # Only gamma on group-even subspaces matters; group's full complement doesn't change it.
  co=Counter();start=time.monotonic()
  for L in product(range(z+1),*(range(s//2+1) for s in gs)):
   g=sum(1<<a for B,l in zip(bl,L) for a in B[:l])
   seen=set();bad=False
   for d in range(5,dmax+1):
    for bs in combinations(ed,d):
     if rank(bs+(4095,))!=d+1:continue
     s=sig(bs,g)
     if s in seen:continue
     seen.add(s)
     if not join(s):certs.append(dict(zero=z,groups=gs,gamma=L,basis=bs));co[d]+=1;bad=True;break
    if bad:break
   if not bad:surv.append(dict(zero=z,groups=gs,gamma=L));co[0]+=1
  print(z,gs,dict(co),'cache',join.cache_info().currsize,'sec',time.monotonic()-start,flush=True)
  json.dump(certs,open('a50-t12-rank9-certs.json','w'));json.dump(surv,open('a50-t12-rank9-survivors.json','w'))
