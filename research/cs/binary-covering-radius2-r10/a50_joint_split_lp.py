from math import comb
from scipy.optimize import milp,linprog,Bounds,LinearConstraint
import numpy as np,time
N=50;E=202
def K(n,j,w):
 return sum((-1)**i*comb(w,i)*comb(n-w,j-i) for i in range(max(0,j-(n-w)),min(j,w)+1))
def solve(cap,centroid):
 W=[w for w in range(0,cap+1,2) if centroid or w%4==2]
 J=[113-w*w//4 for w in W];m=len(W)
 # Every even i mixed dual split coefficient is nonnegative integer.
 AA=[[K(N,i,(N-w)//2) for w in W] for i in range(0,N+1,2)]
 BB=[[K(E,j,w) for w in J] for j in range(E+1)]
 EQ=[([1]*m,1023),([w*w for w in W],48700)]
 # Parseval 1024*50-2500 = 48700
 if centroid:EQ.append(([int(w%4==0) for w in W],512))
 small=[(i,j) for i in range(0,8,2) for j in range(7-i) if i+j>=2]
 q=len(small);rows=[r+[0]*q for r,v in EQ];rhs=[v for r,v in EQ];lo=np.zeros(m+q);hi=np.full(m+q,np.inf)
 for s,(i,j) in enumerate(small):
  v=comb(N,i)*comb(E,j);a=[x*y for x,y in zip(AA[i//2],BB[j])]
  rows.append(a+[-1024*(s==t) for t in range(q)]);rhs.append(-v)
  if (i,j)==(0,2):hi[m+s]=909
  if (i,j)==(2,0):hi[m+s]=0 # no duplicate A columns
  if (i,j)==(4,0):lo[m+s]=(E+2)//3
  if (i,j)==(2,1):lo[m+s]=404;hi[m+s]=2222
 G=[];H=[]
 for ii,a in enumerate(AA):
  i=ii*2
  for j,b in enumerate(BB):
   r=[x*y for x,y in zip(a,b)];v=comb(N,i)*comb(E,j);scale=max(1,max(abs(x) for x in r),v)
   G.append([x/scale for x in r]+[0]*q);H.append(-v/scale)
 A=np.asarray(rows,float);B=np.asarray(rhs,float);sc=np.maximum(1,np.maximum(np.abs(A).max(axis=1),np.abs(B)))
 c=np.zeros(m+q)
 lp=linprog(c,A_ub=-np.asarray(G),b_ub=-np.asarray(H),A_eq=A/sc[:,None],b_eq=B/sc,bounds=list(zip(lo,hi)),method='highs')
 if not lp.success:print('LP',cap,centroid,lp.message,flush=True);return
 r=milp(c,integrality=np.ones(m+q),bounds=Bounds(lo,hi),constraints=[LinearConstraint(A/sc[:,None],B/sc,B/sc),LinearConstraint(np.asarray(G),np.asarray(H),np.inf)],options={'time_limit':10})
 if r.x is None:print('MILP',cap,centroid,r.message,flush=True);return
 x=[int(round(a))for a in r.x];errs=[]
 if any(sum(a*b for a,b in zip(row,x))!=v for row,v in zip(rows,rhs)):errs.append('eq')
 for ii,a in enumerate(AA):
  for j,b in enumerate(BB):
   v=comb(N,2*ii)*comb(E,j)+sum(u*y*z for u,y,z in zip(x,a,b))
   if v<0 or v%1024:errs.append((2*ii,j))
 print('RESULT',cap,centroid,'exact',not errs,'errs',len(errs),'weights',list(zip(W,x[:m])),flush=True)
for cap in (16,14,12,10):
 for g in (0,1):solve(cap,g)
