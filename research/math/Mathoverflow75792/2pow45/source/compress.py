from g_target import *
from functools import lru_cache
x=json.load(open('intcomplexity/gtarget45.json'));E=x['E'];F={n:{int(p):e for p,e in f.items()} for n,f in x['factorizations']};M={int(n):k for n,k in x['max_false'].items()}
def divisors(n):
 ds=[1]
 for p,e in reversed(list(F[n].items())):ds=[p**i*x for i in range(e+1) for x in ds]
 return ds

def blocked(n,k):return cheap(E,n,k) or M.get(n,-1)>=k
@lru_cache(None)
def row(n):
 k=M[n];assert 4+E[max(k-4,0)]<n
 deps=[];digits=[]
 for d in range(1,4):
  v=n-d;b=max(0,k-d);assert blocked(v,b),(n,k,d)
  if not cheap(E,v,b):deps.append(v)
 for u in divisors(n):
  v=n//u
  if not 1<u<=v:continue
  opts=[]
  for a in range(k):
   b=k-a-1
   if blocked(u,a) and blocked(v,b):
    rem=[z for z,c in [(u,a),(v,b)] if not cheap(E,z,c)]
    opts.append((len(rem),sum(M[r] for r in rem),a,rem))
  assert opts,(n,k,u,v)
  _,_,a,rem=min(opts);digits.append(a);deps.extend(rem)
 z=sum(a*100**i for i,a in enumerate(digits));return {'m':n,'k':k,'fs':list(F[n].items()),'code':z,'deps':sorted(set(deps))}
seen=set();todo=[2**45];rows=[]
while todo:
 n=todo.pop()
 if n in seen:continue
 seen.add(n);r=row(n);rows.append(r);todo.extend(r['deps'])
rows.sort(key=lambda r:r['m']);print('compressed rows',len(rows),'primes',len({p for r in rows for p,e in r['fs']}),'bytes',len(json.dumps(rows)),'maxprime',max(p for r in rows for p,e in r['fs']));json.dump(rows,open('intcomplexity/rows45.json','w'))
