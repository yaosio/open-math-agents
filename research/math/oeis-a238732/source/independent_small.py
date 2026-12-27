"""Independent literal checker: trial division primes; iterate all n,m and primes."""
import math,sys,time
N=int(sys.argv[1])if len(sys.argv)>1 else 1000
def prime(p):
 return p>=2 and all(p%k for k in range(2,math.isqrt(p)+1))
ps=[p for p in range(2,N+1)if prime(p)]
cases=resid=0;t=time.perf_counter()
for n in range(3,N+1):
 p0=max(p for p in ps if p<n)
 for m in range(4,n+1):
  cases+=1
  if 2*m<=n-p0:resid+=1
  ok=False
  for p in reversed(ps):
   if p>=n:continue
   q=(n-p)//m
   if math.isqrt(q)**2==q:ok=True;break
  assert ok,(n,m)
print('N',N,'all pairs',cases,'residual pairs',resid,'seconds',time.perf_counter()-t)
