"""Verify that each split witness can be recovered from the local claim dependencies, so no per-split digit string is needed."""
import json,sys,time,collections,re
sys.set_int_max_str_digits(0)
from frontier import upper
from range_shared import cheap as cheap_g
lo,hi=map(int,sys.argv[1:3]);mode=sys.argv[3];K=2*hi-1;E=upper(K);T=time.perf_counter();data=json.load(open(sys.argv[4]));R={r['m']:r['k'] for r in data};tables=[]
for m,b in re.findall(r'm(\d+)b(\d+)',mode):
 m,b=int(m),int(b);x=json.load(open(f'intcomplexity/periodic-{m}-{b}.json'));tables.append((m,b,x['small'],x['C']))
def cheap(n,k):
 if cheap_g(E,n,k):return True
 for m,b,S,C in tables:
  if k<b:
   if S[k][n%m]<n:return True
  else:
   q,j=divmod(k-b,3)
   if C[j][n%m]*3**q<n:return True
 return False
cnt=collections.Counter();fail=[];digits=0;T=time.perf_counter()
from functools import lru_cache
@lru_cache(None)
def baseline(n):
 l,h=0,K
 while l<h:
  mid=(l+h+1)//2
  if cheap(n,mid):l=mid
  else:h=mid-1
 return l
for r in data:
 k=r['k'];deps={n:R[n] for n,c in r['direct'] if not cheap(n,c)};digits+=len(str(r['code']))+len(str(r['addCode']))
 def blocked(n,a):cnt['checks']+=1;return deps.get(n,-1)>=a or cheap(n,a)
 for x,y in zip(r['direct'][::2],r['direct'][1::2]):
  u,v=x[0],y[0];cnt['splits']+=1;opts=[]
  # Each candidate is still checked on both sides; no trust in estimates.
  if u in deps:opts.append(min(k-1,deps[u]))
  if v in deps:opts.append(max(0,k-1-deps[v]))
  if u<=1024:opts.append(min(k-1,baseline(u)))
  b=(1893*(u.bit_length()-1))//1000
  opts.extend(max(0,min(k-1,b+i)) for i in [2,3,1,4,0,5,-1])
  found=False
  for i,a in enumerate(dict.fromkeys(opts)):
   if blocked(u,a) and blocked(v,k-a-1):cnt['try'+str(i)]+=1;found=True;break
  if not found:
   l,h=0,k-1
   while l<h:
    mid=(l+h+1)//2
    if blocked(u,mid):l=mid
    else:h=mid-1
   cnt['binary']+=1
   assert blocked(u,l) and blocked(v,k-l-1)
print('rows',len(data),'counts',cnt,'checks/split',cnt['checks']/cnt['splits'],'digit bytes removable',digits,'seconds',time.perf_counter()-T)
