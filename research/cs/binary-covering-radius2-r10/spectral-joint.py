from math import comb,isqrt
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
def K(n,j,k):
 return sum((-1)**i*comb(k,i)*comb(n-k,j-i) for i in range(max(0,j-(n-k)),min(j,k)+1))
def solve(n):
 E=comb(n,2)-1023
 W=[w for w in range(n%2,n,2) if n-2-2*E<=w*w<=n-2+2*E]
 weights=[(2*E+n-2-w*w)//4 for w in W]
 A=[[K(n,j,(n-w)//2) for w in W] for j in range(0,n+1,2)]
 B=[[K(E,j,w) for w in weights] for j in range(E+1)]
 # small exact coefficients and integrality
 small=[(i,j) for i in range(0,n//2+1) for j in range(E+1) if 2<=2*i+j<=10]
 m=len(W); q=len(small)
 eq=[([1]*m,1023),([w*w for w in W],1024*n-n*n)]
 rows=[r+[0]*q for r,_ in eq]; vals=[v for _,v in eq]
 for s,(i,j) in enumerate(small):
  rows.append([a*b for a,b in zip(A[i],B[j])]+[-1024*(s==h) for h in range(q)])
  vals.append(-comb(n,2*i)*comb(E,j))
 lo=np.zeros(m+q); hi=np.full(m+q,np.inf)
 B4idx=m+small.index((2,0))
 lo[B4idx]=(E+2)//3;hi[B4idx]=isqrt(E+1)*E//6
 c=np.zeros(m+q);c[B4idx]=1
 a=np.array(rows,float); b=np.array(vals,float); scale=np.maximum(1,abs(a).max(axis=1))
 ineq=[]; const=[]
 for i,aj in enumerate(A):
  for j,bj in enumerate(B):
   r=[a*b for a,b in zip(aj,bj)]
   v=comb(n,2*i)*comb(E,j)
   f=max(1,max(abs(x) for x in r),v)
   ineq.append([x/f for x in r]+[0]*q);const.append(v/f)
 res=milp(c, integrality=np.ones_like(c),bounds=Bounds(lo,hi),
    constraints=[LinearConstraint(a/scale[:,None],b/scale,b/scale),
                 LinearConstraint(np.array(ineq,float),-np.array(const,float),np.inf)],
    options={'time_limit':5})
 print(n, res.message)
 if res.x is None:return
 x=list(map(int,np.rint(res.x)))
 print('W=',W,'x=',x[:m], 'B4=',x[B4idx])
 assert all(sum(a*b for a,b in zip(r,x))==v for r,v in zip(rows,vals))
 fail=[]
 for i,aj in enumerate(A):
  for j,bj in enumerate(B):
   v=comb(n,2*i)*comb(E,j)+sum(c*a*b for c,a,b in zip(x,aj,bj))
   if v%1024 or v<0: fail.append((2*i,j,v%1024,v<0))
 print('exact fail:',len(fail),fail[:20])
solve(47)

# Independent exact verification of the known relaxation witness,
# including all odd degrees on the centroid-normalized unaugmented code.
def exact_odd_witness(n, W, x):
 E=comb(n,2)-1023
 weights=[(2*E+n-2-w*w)//4 for w in W]
 signed=[w if w%4==n%4 else -w for w in W]
 A=[[K(n,j,(n-w)//2) for w in signed] for j in range(n+1)]
 B=[[K(E,j,w) for w in weights] for j in range(E+1)]
 for i,aj in enumerate(A):
  for j,bj in enumerate(B):
   v=comb(n,i)*comb(E,j)+sum(c*a*b for c,a,b in zip(x,aj,bj))
   assert v>=0 and v%1024==0,(i,j,v)
 print('unaugmented exact witness passed',n)
exact_odd_witness(47,[1,3,5,7,9,11],[9,2,373,506,108,25])
