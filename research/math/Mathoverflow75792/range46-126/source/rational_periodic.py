"""Rational-tail bound: retain precision when certifying a short periodic base table."""
import numpy as np,sys,time,json
from frontier import upper
from range_shared import cheap
from collections import Counter
p='intcomplexity';m=int(sys.argv[1]);B=int(sys.argv[2]);D=3**int(sys.argv[3]);A=np.load(f'{p}/res-{m}-117.npy').tolist();E=upper(2*B+4+117);T=time.perf_counter();C=[[max((A[k][r]*D+3**((k-B)//3)-1)//3**((k-B)//3) for k in range(B+j,118,3)) for r in range(m)] for j in range(3)]
def U(k,r):
 if k<B:return A[k][r]*D
 q,j=divmod(k-B,3);return C[j][r]*3**q
for step in range(100):
 changed=0
 for a in range(1,B+3):
  for b in range(a,B+3):
   k=a+b
   if k<B:continue
   d,j=divmod(k-B,3);W=3**d
   for r in range(m):
    x=U(a,r)
    if not x:continue
    for s in range(m):
     y=U(b,s)
     if not y:continue
     for z,t,den in ((x+y,(r+s)%m,W),(x*y,r*s%m,D*W)):
      need=(z+den-1)//den
      if need>C[j][t]:changed+=1;C[j][t]=need
 print(m,B,'pass',step,'changes',changed,'sec',time.perf_counter()-T,flush=True)
 if not changed:break
else:raise RuntimeError('did not converge')
for a in range(1,B+3):
 for b in range(1,B+3):
  for r in range(m):
   x=U(a,r)
   for s in range(m):
    y=U(b,s)
    if x and y:
     assert x+y<=U(a+b,(r+s)%m) and x*y<=D*U(a+b,r*s%m),(a,b,r,s)
rs=json.load(open(f'{p}/rows-mod-46-59.json'));E117=upper(117);hits=Counter()
for R in rs:
 for n,k in R['direct']:
  if cheap(E117,n,k):continue
  if A[k][n%m]<n:hits['exact']+=1
  if U(k,n%m)<D*n:hits['periodic']+=1
print('hits',hits,'table cells',(B+3)*m,'denominator',D,flush=True)
json.dump({'m':m,'B':B,'small':[[v*D for v in row] for row in A[:B]],'C':C,'D':D},open(f'{p}/rat-periodic-{m}-{B}-{sys.argv[3]}.json','w'))
