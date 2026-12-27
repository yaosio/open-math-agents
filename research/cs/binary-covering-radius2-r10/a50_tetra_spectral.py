from itertools import product
from math import comb
import numpy as np
from scipy.optimize import linprog,milp,Bounds,LinearConstraint
def K(n,j,w):return sum((-1)**i*comb(w,i)*comb(n-w,j-i) for i in range(max(0,j-(n-w)),min(j,w)+1))
def model(t,centroid):
 s=46-2*t;n=t+s;E=203-t*t;V=[]
 for x,y in product(range(-t,t+1,2),range(-s,s+1,2)):
  w=4+2*x+y;r=(w*w-2*x*x-46)//2
  if abs(w)>16 or abs(r)>E:continue
  if not centroid and w%4!=2:continue
  # unweighted coverage O=D+S at least four at q outside D
  cross=(n*n-(x+y)**2)//4
  if cross<256-2*t+2*x or comb(n,2)-cross<252-2*t-2*x:continue
  V.append((x,y,w,r))
 if not V:return None
 X,Y,W,R=np.array(V,dtype=np.int64).T;N=len(V);C=t+s
 eq=[];rhs=[];ub=[];h=[]
 eq.append(np.ones(N,dtype=np.int64));rhs.append(127)
 for Z,z in [(X,t),(Y,s),(R,E)]:eq.append(Z);rhs.append(-z) # R0=0
 eq += [X*X,Y*Y,X*Y];rhs += [128*t-t*t,128*s-s*s,-t*s]
 if centroid:eq.append((W%4==0).astype(np.int64));rhs.append(64)
 # total residual >= 6DDD+5DDS+3DSS, equivalently 2x^3+5x²y+3xy² <=256 E
 F=2*X**3+5*X*X*Y+3*X*Y*Y;f0=2*t**3+5*t*t*s+3*t*s*s
 ub.append(F);h.append(256*E-f0)
 # S-S-S + D-S-S + D-D-S count >= 4s ordered; 2 y R - x² y -2 x y² >=0
 F=2*Y*R-X*X*Y-2*X*Y*Y;f0=2*s*E-t*t*s-2*t*s*s
 ub.append(-F);h.append(f0)
 # MacWilliams all coefficients, nonnegative; exact zero forms of degree1,2
 aa=[[K(t,i,(t-x)//2) for x in X] for i in range(t+1)]
 bb=[[K(s,j,(s-y)//2) for y in Y] for j in range(s+1)]
 small=[]
 for i in range(t+1):
  for j in range(s+1):
   a=np.array([x*y for x,y in zip(aa[i],bb[j])],dtype=object);v=comb(t,i)*comb(s,j)
   if 1<=i+j<=2:eq.append(a);rhs.append(-v)
   else:ub.append(-a);h.append(v)
   if 3<=i+j<=5:small.append((a,v))
 m=len(small)
 # low degree dual coefficient integrality
 eq=[list(x)+[0]*m for x in eq];ub=[list(x)+[0]*m for x in ub]
 for k,(a,v) in enumerate(small):
  eq.append(list(a)+[-128*(k==i)for i in range(m)]);rhs.append(-v)
 A=np.array(eq,float);B=np.array(rhs,float);G=np.array(ub,float);H=np.array(h,float)
 sc=np.maximum(1,np.maximum(abs(A).max(axis=1),abs(B)));gs=np.maximum(1,np.maximum(abs(G).max(axis=1),abs(H)))
 return V,eq,rhs,ub,h,A/sc[:,None],B/sc,G/gs[:,None],H/gs,N,m
def solve(t,g):
 m=model(t,g)
 if m is None:print(t,g,'NO types');return
 V,eq,rhs,ub,h,A,B,G,H,N,M=m
 l=linprog(np.zeros(N+M),A_eq=A,b_eq=B,A_ub=G,b_ub=H,bounds=(0,None),method='highs')
 if not l.success:print(t,g,'types',N,'LP',l.status,flush=True);return
 z=milp(np.zeros(N+M),integrality=np.ones(N+M),bounds=Bounds(0,np.inf),constraints=[LinearConstraint(A,B,B),LinearConstraint(G,-np.inf,H)],options={'time_limit':3})
 if z.x is not None:
  w=[int(round(x))for x in z.x];ok=all(sum(x*y for x,y in zip(a,w))==b for a,b in zip(eq,rhs))and all(sum(x*y for x,y in zip(a,w))<=b for a,b in zip(ub,h));print(t,g,'types',N,'integer',ok,'nonzero',sum(w[:N][i]>0 for i in range(N)),flush=True)
 else:print(t,g,'types',N,'MILP',z.status,flush=True)
if __name__=='__main__':
 for t in range(11,0,-1):
  for g in (0,1):solve(t,g)
