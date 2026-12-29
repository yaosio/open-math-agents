"""Strengthen mod9 norm lower bounds with exact modulo27 trace sum per omission.
The sign-sum over 64 characters =100−3Σn_i(0)+9Σn_ij(0,0) modulo27.
Each conjugate pair contributes trace 2x−y in Z[omega].
"""
# Import function definitions without running earlier profile driver.
exec(open('exact_mod9_fourier_profiles.py').read().split('# Independent random actual')[0])
from functools import lru_cache
@lru_cache(None)
def options(a,b,slack):
 mn=int(N[a,b]);cap=mn+3*slack;lim=int((4*cap/3)**.5)+1;v={}
 for x in range(-lim,lim+1):
  if x%9!=a:continue
  for y in range(-lim,lim+1):
   if y%9!=b:continue
   norm=x*x-x*y+y*y
   if norm>cap:continue
   r=(2*x-y)%27;c=(norm-mn)//3;v[r]=min(v.get(r,999),c)
 return list(v.items())
for f in sorted(P.glob('mod9-profile-*.json')):
 d=json.load(open(f));p=d['p'];goal=d['F6'];best=999;surv=0;examples=[]
 for ids,cub,lower in d['examples']:
  pm=[dec(x) for x in ids];singles=[None]*7
  for (i,j),n in zip(E,pm):singles[i]=n.sum(axis=1);singles[j]=n.sum(axis=0)
  x,y=residue(singles,pm,[cub]);x=x[0];y=y[0];slack=goal-lower;extra=0
  for o in range(7):
   target=(100-3*sum(singles[i][0] for i in range(7) if i!=o)+9*sum(int(n[0,0]) for (i,j),n in zip(E,pm) if o not in (i,j)))%27
   dp={0:0}
   for i in range(32*o,32*(o+1)):
    nd={}
    for r,c in dp.items():
     for u,v in options(int(x[i]),int(y[i]),slack):
      if c+v<=slack:rr=(r+u)%27;nd[rr]=min(nd.get(rr,999),c+v)
    dp=nd
   extra+=dp.get(target,999)
  best=min(best,lower+extra)
  if lower+extra<=goal:surv+=1;examples.append((ids,cub,lower,extra))
 print(p,goal,'min combined',best,'survivors',surv,flush=True)
 (P/('mod27-profile-'+str(p[0])+'-'+str(d['F2'])+'.json')).write_text(json.dumps({'p':p,'F2':d['F2'],'F6':goal,'min':best,'passed':surv,'examples':examples}))
