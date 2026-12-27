from a50_t12_rank8_paired import *
import json
groups=set()
for c in compositions(12,8):
 wh=[sum(c[i] for i in range(1,8) if (i&j).bit_count()%2) for j in range(1,8)]
 if min(wh)>=4 and not any(x%2 for x in wh):groups.add((c[0],tuple(sorted([x for x in c[1:] if x],reverse=True))))
certs=[]
res=json.load(open('a50-t12-rank8-residual-certs.json'))
for z,gs in sorted(groups):
 if z>=2:
  certs.append(dict(zero=z,groups=gs,basis=[1,2]));continue
 sizes=[z]+list(gs);bl=[];i=0
 for s in sizes:bl.append(list(range(i,i+s)));i+=s
 ed=[1<<i for i in bl[0]]+[(1<<a)|(1<<b) for b0 in bl[1:] for a,b in combinations(b0,2)]
 found=False
 for d in (2,3,4):
  for bs in combinations(ed,d):
   if rank(bs+(4095,))!=d+1:continue
   s=signature(bs,0)
   if not feasible(s):
    certs.append(dict(zero=z,groups=gs,basis=bs));found=True;break
  if found:break
 if not found:
  cl=[c for c in res if c['col'].count(0)==z and tuple(sorted(Counter(c['col'][z:]).values(),reverse=True))==gs]
  assert len(cl)==1
  certs.append(dict(zero=z,groups=gs,**cl[0]))
print('PASS',len(certs),Counter(len(c['basis']) for c in certs))
json.dump(certs,open('a50-t12-rank8-certs.json','w'),indent=2)
