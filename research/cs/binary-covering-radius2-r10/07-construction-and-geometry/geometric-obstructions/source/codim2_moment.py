"""Necessary 2D dual-line moment LP for small covering bases."""
from itertools import combinations_with_replacement,combinations
from math import comb
from scipy.optimize import linprog
import numpy as np

def lines(N,parity,has0):
 W=[]
 for b in range(1,N):
  w=N-2*b
  if parity==0 and b%2:continue
  if min(b,N-b)<=16:continue # conditional no extreme 16 split
  E=b*(N-b)-512
  if E<0:continue
  if b%2 and b*E<512-(N-b):continue
  if (N-b)%2 and (N-b)*E<512-b:continue
  W.append(w)
 out=[]
 for a,b,c in combinations_with_replacement(W,3):
  if any((N+x)%4 for x in (a+b+c,a-b-c,-a+b-c,-a-b+c)):continue
  s=[(N+x)//4 for x in (a+b+c,a-b-c,-a+b-c,-a-b+c)]
  if min(s)<0:continue
  E=[None]+[sum(s[j]*s[j^d] for j in range(4) if j<j^d)-256 for d in (1,2,3)]
  if min(E[1:])<0 or sum(comb(x,2) for x in s)<255:continue
  # Group algebra parity cancellation: (A_j C_(i^j)+A_k C_(i^k)) = (n_j+n_k) A_i.
  if any((s[j]^s[k])&1 and s[j]*E[i^j]+s[k]*E[i^k]<256-s[i]
         for i in range(4) for j,k in combinations([j for j in range(4) if j!=i],2)):continue
  # For odd total, C_e*C_f is precisely the pair product whose opposite pair has odd total.
  if N%2 and any(E[e]*E[f]+E[e^f]+s[j]*s[j^(e^f)]<256
      for e,f in combinations((1,2,3),2)
      for j in range(4) if j<j^(e^f) and (s[j]+s[j^(e^f)])%2):continue
  out.append((a,b,c))
 return W,out

def run(N,par,has0):
 W,L=lines(N,par,has0)
 # use normalized weights first, second, cross; quartic moment and product-squared pair identity uses unknown B4.
 M=1024; S1=M*has0-N;S2=M*N-N*N
 def fun(t):
  a,b,c=t
  return [1,a+b+c,a*a+b*b+c*c,a*b+b*c+c*a,sum((x*x)%4!=N*N%4 for x in t),
          sum(x**4 for x in t)/511 + 2*(a*a*b*b+b*b*c*c+c*c*a*a)]
 rhs=[1023*511//3,511*S1,511*S2,(S1*S1-S2)//2,511*(512 if par else 0), S2*S2]
 # parity count above for even N detects odd b via w mod4 instead.
 if N%2==0:
  def fn(t):
   q=fun(t);q[4]=sum((N-x)%4!=0 for x in t);return q
 else:
  def fn(t):q=fun(t);q[4]=0;return q
 A=np.array([fn(t)for t in L]).T
 # fourth moment upper/lower based B4.
 # sum W^4 /1024 = 3N^2-2N+24B4, including zero char
 E=comb(N,2)-1023
 from math import ceil
 lo=M*(3*N*N-2*N+24*ceil(E/3))-N**4
 hi=M*(3*N*N-2*N+24*(E*(9 if N==48 else 11)//6))-N**4
 v=A.T[:,0]*0+np.array([sum(x**4 for x in t)/511 for t in L])
 b=np.array(rhs,dtype=float);scale=np.maximum(1,np.abs(A).max(axis=1));A=A/scale[:,None];b=b/scale
 res=linprog(v,A_ub=np.array([v,-v]),b_ub=[hi,-lo],A_eq=A,b_eq=b,bounds=(0,None),method='highs')
 print(N,par,has0,'allowed W',W,'lines',len(L),res.message,'B4 lower',None if not res.success else (res.fun+N**4-M*(3*N*N-2*N))/(M*24),flush=True)
 if res.success:
  print([(t,round(x,2))for t,x in zip(L,res.x)if x>1e-6])
if __name__=='__main__':
 for N in (48,49):
  for p in ([0,1]if N==48 else[0]):
   for z in (0,1):run(N,p,z)
