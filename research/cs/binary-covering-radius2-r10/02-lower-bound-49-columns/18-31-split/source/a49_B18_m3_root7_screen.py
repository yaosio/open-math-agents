import json,collections,numpy as np,time
from scipy.optimize import milp,Bounds,LinearConstraint
D=json.load(open('a49-B18-m3-triangle-filter-rem.json'));n=32
H=np.array([[(-1)**((j&k).bit_count()%2)for j in range(n)]for k in range(1,n)],float)
def proj(v):
 b=[v];S={0,v}
 for j in range(6):
  x=1<<j
  if x not in S:b.append(x);S|={y^x for y in S}
 assert len(b)==6
 f={}
 for u in range(64):
  w=0
  for j,x in enumerate(b):
   if u>>j&1:w^=x
  f[w]=u>>1
 return f
out=[];rem=[]
for id,A in D:
 t=time.monotonic();status=None;seen=set()
 # prioritize small number of permitted spectra, many weight3 characters.
 options=[]
 for v in A:
  f=proj(v);a=tuple(sorted(f[x]for x in A if x!=v))
  C=collections.Counter(a);B=np.array([C[j]+7*(j==0)for j in range(n)]);X=H@B;lim=13-abs(X)
  score=sum(np.log2(lim+1))
  options.append((score,v,a))
 for _,v,a in sorted(options):
  if a in seen:continue
  seen.add(a)
  C=collections.Counter(a);M=np.array([[7*int(x==y)+C[x^y]for y in range(n)]for x in range(n)],float)
  X=H@np.array([C[j]+7*(j==0)for j in range(n)]);lim=13-abs(X);ub=np.full(n,8);ub[0]=0
  r=milp(np.zeros(n),integrality=np.ones(n),bounds=Bounds(np.zeros(n),ub),constraints=[LinearConstraint(M,np.full(n,16),np.full(n,np.inf)),LinearConstraint(np.ones((1,n)),[31],[31]),LinearConstraint(H,-lim,lim)],options={'time_limit':1})
  if r.status==2:status=(id,v,a);out.append(status);break
 if status is None:rem.append((id,A))
 print(id,'SCREEN'if status else 'LEAVE','tries',len(seen),'seconds',round(time.monotonic()-t,2),flush=True)
json.dump(out,open('a49-B18-m3-root7-screen.json','w'));json.dump(rem,open('a49-B18-m3-root7-screen-rem.json','w'))
print('screened',len(out),'remaining',len(rem))
