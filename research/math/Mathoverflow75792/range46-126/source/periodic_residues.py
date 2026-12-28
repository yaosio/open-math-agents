"""Finite certificate for a global residue bound: whenever a>=B+3, replacing a by a-3 divides its bound, and the target bound, by 3. Only pairs a,b<=B+2 need checking."""
import numpy as np,sys,time,json
from frontier import upper
from range_shared import cheap
from collections import Counter
p='intcomplexity';m=int(sys.argv[1]);B=int(sys.argv[2]);A=np.load(f'{p}/res-{m}-117.npy').tolist();E=upper(2*B+4+117);T=time.perf_counter();C=[[max((A[k][r]+3**((k-B)//3)-1)//3**((k-B)//3) for k in range(B+j,118,3)) for r in range(m)] for j in range(3)]
def U(k,r):
 if k<B:return A[k][r]
 q,j=divmod(k-B,3);return min(E[k],C[j][r]*3**q)
for step in range(100):
 changed=0;maxrel=0
 for a in range(1,B+3):
  for b in range(a,B+3):
   k=a+b
   if k<B:continue
   d,j=divmod(k-B,3);D=3**d
   for r in range(m):
    x=U(a,r)
    if not x:continue
    for s in range(m):
     y=U(b,s)
     if not y:continue
     for z,t in ((x+y,(r+s)%m),(x*y,r*s%m)):
      z=min(z,E[k]);need=(z+D-1)//D
      if need>C[j][t]:changed+=1;C[j][t]=need
 print(m,B,'pass',step,'changes',changed,'sec',time.perf_counter()-T,flush=True)
 if not changed:break
else:raise RuntimeError('did not converge')
# Verify actual closure including low costs.
for a in range(1,B+3):
 for b in range(1,B+3):
  for r in range(m):
   x=U(a,r)
   for s in range(m):
    y=U(b,s)
    if x and y:
     assert (x+y<=U(a+b,(r+s)%m) or E[a+b]<=U(a+b,(r+s)%m)) and (x*y<=U(a+b,r*s%m) or E[a+b]<=U(a+b,r*s%m)),(a,b,r,s)
rs=json.load(open(f'{p}/rows-mod-46-59.json'));E117=upper(117);hits=Counter()
for R in rs:
 for n,k in R['direct']:
  if cheap(E117,n,k):continue
  if A[k][n%m]<n:hits['exact']+=1
  if U(k,n%m)<n:hits['periodic']+=1
print('hits',hits,'table cells',(B+3)*m,'coef',C,flush=True)
json.dump({'m':m,'B':B,'small':A[:B],'C':C},open(f'{p}/periodic-{m}-{B}.json','w'))
