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
for r in data:
 k=r['k'];deps={n:R[n] for n,c in r['direct'] if not cheap(n,c)};digits+=len(str(r['code']))+len(str(r['addCode']))
 def blocked(n,a):return deps.get(n,-1)>=a or cheap(n,a)
 for x,y in zip(r['direct'][::2],r['direct'][1::2]):
  u,v=x[0],y[0];l,h=0,k-1
  while l<h:
   mid=(l+h+1)//2
   if blocked(u,mid):l=mid
   else:h=mid-1
  cnt['splits']+=1
  if not(blocked(u,l) and blocked(v,k-l-1)):
   fail.append((r['m'],k,x,y,l));cnt['fallback']+=1
   assert blocked(u,x[1]) and blocked(v,y[1])
print('rows',len(data),'splits',cnt,'digit bytes removable',digits,'seconds',time.perf_counter()-T,'first failures',fail[:3])
