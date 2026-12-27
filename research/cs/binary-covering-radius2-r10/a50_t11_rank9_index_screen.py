from a50_t11_rank9_joins import *
from a50_marginal_index_join import build_solver
join=build_solver(feasible)
import json
if __name__=='__main__':
 import sys
 dmax=int(sys.argv[1]);certs=[];surv=[]
 for w in (4,6,8,10):
  z=11-w;gs=(w,);bl=[list(range(z)),list(range(z,11))]
  ed=[1<<i for i in bl[0]]+[(1<<z)|(1<<a) for a in bl[1][1:]]
  co=Counter();start=time.monotonic()
  for L in product(range(z+1),range(w//2+1)):
   # For even nonzero group, gamma complement preserves total parity.
   if sum(L)%2:continue
   g=sum(1<<a for B,l in zip(bl,L) for a in B[:l]);bad=False;seen=set()
   for d in range(4,dmax+1):
    for bs in combinations(ed,d):
     if rank(bs+(2047,))!=d+1:continue
     s=sig(bs,g)
     if s in seen:continue
     seen.add(s)
     if not join(s):certs.append(dict(zero=z,groups=gs,gamma=L,basis=bs));co[d]+=1;bad=True;break
    if bad:break
   if not bad:surv.append(dict(zero=z,groups=gs,gamma=L));co[0]+=1
   print('class',z,w,L,'excluded' if bad else 'live','sec',time.monotonic()-start,flush=True)
  print('group',z,gs,dict(co),'cache',join.cache_info().currsize,'sec',time.monotonic()-start,flush=True)
  json.dump(certs,open('a50-t11-rank9-certs.json','w'));json.dump(surv,open('a50-t11-rank9-survivors.json','w'))
