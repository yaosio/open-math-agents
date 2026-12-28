"""One common-factorization family: packed divisor-complement closure tests. Exact integer arithmetic, independently compared to per-split checks."""
import json,sys,time,math,collections,re
from functools import lru_cache
from frontier import upper
from range_shared import cheap as cheap_g
sys.set_int_max_str_digits(0);mode=sys.argv[1];src=sys.argv[2];K=129;E=upper(K);data=json.load(open(src));R={r['m']:r['k'] for r in data};T=time.perf_counter();tables=[]
if mode.startswith('p'):specs=[(27,int(mode[1:]))]
else:specs=[(int(m),int(b)) for m,b in re.findall(r'm(\d+)b(\d+)',mode)]
for m,b in specs:
 z=json.load(open(f'intcomplexity/periodic-{m}-{b}.json'));tables.append((m,b,z['small'],z['C']))
def cheap(n,k):
 if cheap_g(E,n,k):return True
 for m,b,S,C in tables:
  if k<b:
   if S[k][n%m]<n:return True
  else:
   q,j=divmod(k-b,3)
   if C[j][n%m]*3**q<n:return True
 return False
@lru_cache(None)
def baseline(n):
 l,h=0,K
 while l<h:
  a=(l+h+1)//2
  if cheap(n,a):l=a
  else:h=a-1
 assert cheap(n,l)
 return l
F=[(2,5),(3,2),(5,2),(7,1),(11,1),(13,1),(31,1),(41,1),(61,1),(151,1),(331,1),(1321,1)]
vals=[1];strides=[]
for p,e in F:
 strides.append(len(vals));vals=[v*p**i for i in range(e+1) for v in vals]
N=len(vals);loc={v:i for i,v in enumerate(vals)};assert len(loc)==N
B=[max(baseline(v),R.get(v,-1)) for v in vals];exact={v:k for v,k in R.items() if v in loc and k>baseline(v)};print('family N',N,'exact rows',len(exact),'of',len(R),'prep seconds',time.perf_counter()-T,flush=True)
w=9;s=w+1;rad=1<<s

def pack(xs):
 z=0
 for x in reversed(xs):assert 0<=x<1<<w;z=(z<<s)+x
 return z
P=pack(B);Q=pack(B[::-1]);ones=((1<<(s*N))-1)//(rad-1);G=ones<<w
@lru_cache(None)
def geometric(stride,a):
 q=1<<(s*stride);return ((q**(a+1))-1)//(q-1)
checked=0;cnt=0;fail=[];t=time.perf_counter()
for r in data:
 m,k=r['m'],r['k']
 if m not in loc:continue
 i=loc[m];A=dict(r['fs']);alpha=[A.get(p,0) for p,e in F];assert i==sum(a*z for a,z in zip(alpha,strides));assert i>0
 mask=math.prod(geometric(z,a) for z,a in zip(strides,alpha));mask-=(1+(1<<(s*i)));mask<<=w
 assert mask>=0
 rev=Q>>(s*(N-1-i));D=G+P+rev-(k-1)*ones
 if D&mask!=mask:fail.append(m)
 assert D&mask==mask,m
 checked+=1;cnt+=math.prod(a+1 for a in alpha)-2
print('packed rows',checked,'directed proper div splits',cnt,'seconds',time.perf_counter()-t,flush=True)
t=time.perf_counter();comp=0
for r in data:
 m,k=r['m'],r['k']
 if m not in loc:continue
 i=loc[m];A=dict(r['fs']);ds=[(0,1)]
 for (p,e),z in zip(F,strides):ds=[(j+a*z,v*p**a) for a in range(A.get(p,0)+1) for j,v in ds]
 for j,v in ds:
  if j==0 or j==i:continue
  assert vals[i-j]*v==m and B[j]+B[i-j]+1>=k
  comp+=1
assert comp==cnt
print('scalar same directed tests',comp,'seconds',time.perf_counter()-t,flush=True)
# Count additive/nonfamily obligations and digits; modular cases only checked in ordinary mathematics here.
C=collections.Counter()
for r in data:
 m=r['m'];f=m in loc;A=r['direct'][:2*min(m-1,E[r['c']-1])]
 for n,k in A:
  C['family add' if f else 'outside add']+=1
  if n in loc and not cheap(n,k):C['add uses family exact']+=1
  elif n not in loc and not cheap(n,k):C['add uses outside exact']+=1
print('additive queries',C,'packed digits',len(str(P)),len(str(Q)),flush=True)
json.dump({'factors':F,'strides':strides,'bounds':B,'exact_indices':[[loc[v],k] for v,k in sorted(exact.items())],'w':w,'packed':P,'reverse':Q},open(f'intcomplexity/family-{mode}-60-65.json','w'))
