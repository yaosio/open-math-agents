from a50_t12_rank8_paired import *
import json
cert=[]
for c in ([1,3,3,1,1,1,1,1],[1,5,1,1,1,1,1,1]):
 col=[i for i,z in enumerate(c) for _ in range(z)]
 assert len(col)==12
 assert all(sum((z&v).bit_count()%2 for z in col)>=4 and sum((z&v).bit_count()%2 for z in col)%2==0 for v in range(1,8))
 E=[]
 for k in range(1,5):
  for ids in combinations(range(12),k):
   z=0
   for i in ids:z^=col[i]
   if z==0:E.append(sum(1<<i for i in ids))
 print('cols',col,'basis candidates',len(E),'weights',Counter(x.bit_count() for x in E),flush=True)
 seen=set();found=False
 for dim in (3,4,5):
  for bs in combinations(E,dim):
   if rank(bs+(4095,))!=dim+1:continue
   s=signature(bs,0)
   if s in seen:continue
   seen.add(s)
   if not feasible(s):
    print('EXCLUDED',col,bs,'dimension',dim,'tested signatures',len(seen),flush=True)
    cert.append(dict(col=col,basis=bs));found=True;break
  if found:break
 if not found:print('SURVIVES',col,len(seen),flush=True)
json.dump(cert,open('a50-t12-rank8-residual-certs.json','w'))
