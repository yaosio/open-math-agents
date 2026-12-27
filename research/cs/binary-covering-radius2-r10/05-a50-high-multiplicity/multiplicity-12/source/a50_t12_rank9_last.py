from a50_t12_rank9_joins import *
import json
surv=json.load(open('a50-t12-rank9-survivors.json'));certs=[];live=[]
for P in surv:
 z=P['zero'];gs=P['groups'];L=P['gamma'];bl=[];i=0
 for s in [z]+list(gs):bl.append(list(range(i,i+s)));i+=s
 if all(s%2==0 for s in gs) and sum(L)%2:
  print('PARITY',P,flush=True);certs.append(dict(P,parity=True));continue
 g=sum(1<<a for B,l in zip(bl,L) for a in B[:l])
 ed=[1<<i for i in bl[0]]+[(1<<b[0])|(1<<a) for b in bl[1:] for a in b[1:]]
 alle=[1<<i for i in bl[0]]+[(1<<a)|(1<<b) for bb in bl[1:] for a,b in combinations(bb,2)]
 seen=set();bad=False;start=time.monotonic()
 for d in range(7,10):
  for bs in combinations(ed,d):
   if rank(bs+(4095,))!=d+1:continue
   s=sig(bs,g)
   if s in seen:continue
   seen.add(s);h=join(s)
   if not h:
    certs.append(dict(P,basis=bs));bad=True;print('EXCLUDED',P,'basis',bs,'d',d,'time',time.monotonic()-start,flush=True);break
   print('positive projection',P,'dim',d,'hist',len(h),flush=True)
  if bad:break
 if not bad:live.append(P);print('SURVIVES',P,flush=True)
 json.dump(certs,open('a50-t12-rank9-last-certs.json','w'));json.dump(live,open('a50-t12-rank9-last-survivors.json','w'))
