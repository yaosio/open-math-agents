"""Generalized compact proof: bound both additive costs by convexity, then certify every feasible smaller summand and divisor by a cost threshold."""
from range_shared import cheap as cheap_g
import json,sys
B=int(sys.argv[4]);D=json.load(open(f"intcomplexity/periodic-27-{B}.json"));S=D["small"];C=D["C"]
def cheap(E,n,k):
 if cheap_g(E,n,k):return True
 if k<B:return S[k][n%27]<n
 q,j=divmod(k-B,3);return C[j][n%27]*3**q<n
import json,time,sys,functools
from functools import lru_cache
from collections import Counter
LO=int(sys.argv[1]);HI=int(sys.argv[2]);FILE=sys.argv[3] if len(sys.argv)>3 else 'intcomplexity/shared-45-65.json';x=json.load(open(FILE));E=x['E'];F={n:{int(p):e for p,e in f.items()} for n,f in x['factorizations']};M={int(n):k for n,k in x['max_false'].items()}
def blocked(n,k):return cheap(E,n,k) or M.get(n,-1)>=k
@lru_cache(None)
def divisors(n):
 ds=[1]
 for p,e in reversed(list(F[n].items())):ds=[p**i*x for i in range(e+1) for x in ds]
 return ds

def merged(a,b):
 for n,k in b.items():a[n]=max(a.get(n,-1),k)
 return a
@lru_cache(None)
def proof(n,k):
 if cheap(E,n,k):return {},None
 assert M.get(n,-1)>=k,(n,k)
 c=next((c for c in range(2,k//2+1) if E[c]+E[k-c]<n),None)
 assert c is not None,(n,k,'no cutoff')
 deps={};direct=[];adds=[];muls=[]
 def pick(u,v):
  opts=[]
  for a in range(k):
   b=k-a-1
   if not(blocked(u,a) and blocked(v,b)):continue
   A,_=proof(u,a);B,_=proof(v,b);new=merged(dict(A),B)
   cost=(sum(m not in deps for m in new),sum(max(0,h-deps.get(m,0)) for m,h in new.items()),len(new),a)
   opts.append((cost,a,b,new))
  assert opts,(n,k,u,v)
  _,a,b,new=min(opts);merged(deps,new);direct.extend([(u,a),(v,b)]);return a
 for u in range(1,min(n,E[c-1]+1)):
  adds.append(pick(u,n-u))
 for u in divisors(n):
  v=n//u
  if 1<u<=v:muls.append(pick(u,v))
 deps[n]=k
 return deps,{'m':n,'k':k,'fs':list(F[n].items()),'c':c,'addCode':sum(a*1000**i for i,a in enumerate(adds)),'code':sum(a*1000**i for i,a in enumerate(muls)),'direct':direct}
T=time.perf_counter();Q={}
for n in range(LO,HI+1):
 R,_=proof(2**n,2*n-1);merged(Q,R);print('root',n,'closure',len(Q),'cache',proof.cache_info().currsize,'seconds',time.perf_counter()-T,flush=True)
seen=set();todo=[2**n for n in range(LO,HI+1)];rows=[]
while todo:
 n=todo.pop()
 if n in seen:continue
 seen.add(n);_,r=proof(n,Q[n]);rows.append(r)
 for v,b in r['direct']:
  if not cheap(E,v,b):assert Q[v]>=b;todo.append(v)
rows.sort(key=lambda r:r['m']);print('rows',len(rows),'primes',len({p for r in rows for p,e in r['fs']}),'cutoffs',Counter(r['c'] for r in rows),'additive checks',sum(min(r['m']-1,E[r['c']-1]) for r in rows),'seconds',time.perf_counter()-T,flush=True)
json.dump(rows,open(f'intcomplexity/rows-periodic-{B}-{LO}-{HI}.json','w'))
