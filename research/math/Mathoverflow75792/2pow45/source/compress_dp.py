"""Minimize a refutation DAG by requiring only the actual requested cost rather than the strongest known bound for every child."""
import json,time,sys
from functools import lru_cache
from g_target import cheap
x=json.load(open('intcomplexity/gtarget45.json'));E=x['E'];F={n:{int(p):e for p,e in f.items()} for n,f in x['factorizations']};M={int(n):k for n,k in x['max_false'].items()}

def blocked(n,k):return cheap(E,n,k) or M.get(n,-1)>=k
@lru_cache(None)
def divisors(n):
 ds=[1]
 for p,e in reversed(list(F[n].items())):ds=[p**i*x for i in range(e+1) for x in ds]
 return ds

def addset(a,b):
 for n,k in b.items():a[n]=max(a.get(n,-1),k)
 return a

@lru_cache(None)
def proof(n,k):
 if cheap(E,n,k):return {},None
 assert M.get(n,-1)>=k and 4+E[max(0,k-4)]<n,(n,k)
 deps={};direct=[];digits=[]
 for d in range(1,4):
  v=n-d;b=max(0,k-d);q,_=proof(v,b);addset(deps,q);direct.append((v,b))
 for u in divisors(n):
  v=n//u
  if not 1<u<=v:continue
  opts=[]
  for a in range(k):
   b=k-a-1
   if not(blocked(u,a) and blocked(v,b)):continue
   A,_=proof(u,a);B,_=proof(v,b);new=addset(dict(A),B)
   cost=(sum(m not in deps for m in new),sum(max(0,c-deps.get(m,0)) for m,c in new.items()),len(new),a)
   opts.append((cost,a,b,new))
  assert opts,(n,k,u,v)
  _,a,b,new=min(opts);digits.append(a);addset(deps,new);direct.extend([(u,a),(v,b)])
 z=sum(a*100**i for i,a in enumerate(digits));deps[n]=k
 return deps,{'m':n,'k':k,'fs':list(F[n].items()),'code':z,'direct':direct}

t=time.perf_counter();Q,_=proof(2**45,89);seen=set();todo=[2**45];rows=[]
while todo:
 n=todo.pop()
 if n in seen:continue
 seen.add(n);_,r=proof(n,Q[n]);rows.append(r)
 for v,b in r['direct']:
  if not cheap(E,v,b):assert Q[v]>=b;todo.append(v)
rows.sort(key=lambda r:r['m']);print('new rows',len(rows),'vs',len(Q),'primes',len({p for r in rows for p,e in r['fs']}),'proof nodes',proof.cache_info(),'seconds',time.perf_counter()-t)
json.dump(rows,open('intcomplexity/rows45-dp.json','w'))
