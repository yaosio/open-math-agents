"""Lower family entries to their inexpensive G baseline whenever all actual certificate split inequalities still hold. Preserve exact selected rows and check every constraint again."""
import json,sys,re,collections,time,math
from functools import lru_cache
from frontier import upper
from range_shared import cheap as cheap_g
sys.set_int_max_str_digits(0);mode=sys.argv[1];data=json.load(open(sys.argv[2]));K=129;E=upper(K);R={r['m']:r['k'] for r in data};T=time.perf_counter();specs=[(27,int(mode[1:]))] if mode.startswith('p') else [(int(m),int(b)) for m,b in re.findall(r'm(\d+)b(\d+)',mode)];tabs=[]
for m,b in specs:
 D=json.load(open(f'intcomplexity/periodic-{m}-{b}.json'));tabs.append((m,b,D['small'],D['C']))
def cheap(n,k):
 if cheap_g(E,n,k):return True
 for m,b,S,C in tabs:
  if k<b:
   if S[k][n%m]<n:return True
  else:
   q,j=divmod(k-b,3)
   if C[j][n%m]*3**q<n:return True
 return False
@lru_cache(None)
def base(n,mode=1):
 l,h=0,K
 while l<h:
  a=(l+h+1)//2
  if (cheap(n,a) if mode else cheap_g(E,n,a)):l=a
  else:h=a-1
 return l
F=[(2,5),(3,2),(5,2),(7,1),(11,1),(13,1),(31,1),(41,1),(61,1),(151,1),(331,1),(1321,1)];vals=[1];strides=[]
for p,e in F:strides.append(len(vals));vals=[v*p**i for i in range(e+1) for v in vals]
loc={v:i for i,v in enumerate(vals)};N=len(vals);G=[base(v,0) for v in vals];B=[max(base(v),R.get(v,-1)) for v in vals];exact={i for i,v in enumerate(vals) if v in R and R[v]>base(v)}
@lru_cache(None)
def outside(n):return max(R.get(n,-1),base(n))
def get(n):return B[loc[n]] if n in loc else outside(n)
uses=[[] for _ in vals];pairs=[]
for r in data:
 k=r['k']
 for x,y in zip(r['direct'][::2],r['direct'][1::2]):
  u,v=x[0],y[0];assert get(u)+get(v)+1>=k;pairs.append((u,v,k))
  if u in loc:uses[loc[u]].append((v,k))
  if v in loc:uses[loc[v]].append((u,k))
before=sum(i not in exact and b>g for i,(b,g) in enumerate(zip(B,G)));C=collections.Counter()
# Prioritize entries without dependencies, then those with least G-raising requirements.
for i in sorted(range(N),key=lambda i:(len(uses[i]),B[i]-G[i],vals[i])):
 if i in exact:continue
 req=max([G[i]]+[max(0,k-1-get(v)) if vals[i]!=v else k//2 for v,k in uses[i]])
 assert req<=B[i];C['lowered']+=req<B[i];B[i]=req
for u,v,k in pairs:assert get(u)+get(v)+1>=k
mod=sum(i not in exact and b>g for i,(b,g) in enumerate(zip(B,G)));print('mode',mode,'family',N,'exact',len(exact),'mod before',before,'after',mod,'lowered',C['lowered'],'all',len(pairs),'split checks preserved','seconds',time.perf_counter()-T,flush=True)
import numpy as np
x=np.arange(N);X=np.stack([(x//s)%(e+1) for (p,e),s in zip(F,strides)],axis=1);b=np.array(B);w=np.round(np.linalg.lstsq(X,b,rcond=None)[0]).astype(int)
def score(w):z=b-X@w;return int(z.max()-z.min()),int(np.abs(z).sum())
for step in range(20):
 best=(score(w),w.copy())
 for i in range(len(w)):
  for d in [-2,-1,1,2]:
   u=w.copy();u[i]+=d;s=score(u)
   if s<best[0]:best=(s,u)
 if (best[1]==w).all():break
 w=best[1]
z=b-X@w;O=int(-z.min());res=(z+O).tolist();print('residual',int(z.min()),int(z.max()),'offset',O,'weights',w.tolist(),'max digit',max(res),flush=True)
json.dump({'factors':F,'strides':strides,'bounds':B,'exact_indices':[[i,B[i]] for i in sorted(exact)],'weights':w.tolist(),'offset':O,'residuals':res,'mode':mode},open(f'intcomplexity/family-min-{mode}-60-65.json','w'))
