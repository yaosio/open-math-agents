from math import comb
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
B,T,E=18,31,46
@lru_cache(None)
def K(n,j,w):
 return sum((-1)**i*comb(w,i)*comb(n-w,j-i)for i in range(max(0,j-(n-w)),min(j,w)+1))
@lru_cache(None)
def maxsq(rem,hi,odd):
 if rem==0:return 0 if odd==0 else -10**9
 if odd<0 or rem<odd:return -10**9
 return max(x*x+maxsq(rem-x,x,odd-x%2)for x in range(1,min(hi,rem)+1))
def run(L,zero=True,U=13,deg=4):
 D=(46-L)//2;C=(31*L-494)//2;cap=maxsq(E,9,L)
 # e energy upper if cap9; from m<=10
 if cap<134 and zero:return False
 V=[]
 for x,y,u in product(range(-B,B+1,2),range(-T,T+1,2),range(-L,L+1,2)):
  if y%4!=T%4 or abs(x)+abs(y)>U or abs(x*y)>E:continue
  if zero and x%4!=B%4:continue
  if (x%4==B%4)!=(u%4==L%4):continue # same centroid parity
  v=(x*y-u)//2;w=(u*y+x)//2
  if abs(v)>D or v%2!=D%2 or abs(w)>C or w%2!=C%2:continue
  V.append((x,y,u,v,w,x*y))
 print('L',L,'zero',zero,'types',len(V),'cap',cap,flush=True)
 G=[];g=[];sizes=[B,T,L,D,C,E]
 for degs in product(range(deg+1),repeat=4):
  if sum(degs)>deg:continue
  idx=[0,1,2,3]
  G.append([-np.prod([K(sizes[a],k,(sizes[a]-q[a])//2)for a,k in zip(idx,degs)],dtype=object)for q in V]);g.append(np.prod([comb(sizes[a],k)for a,k in zip(idx,degs)],dtype=object))
 # unary C and mixed C/S or C/T degrees <=3; C can be large
 for a,b in product(range(4),repeat=2):
  if a+b>3:continue
  for ix in [0,1,2,3]:
   G.append([-K(C,a,(C-q[4])//2)*K(sizes[ix],b,(sizes[ix]-q[ix])//2)for q in V]);g.append(comb(C,a)*comb(sizes[ix],b))
 G += [[z*z for x,y,u,v,w,z in V],[v*v for x,y,u,v,w,z in V],[-u*v for x,y,u,v,w,z in V],[w*w for x,y,u,v,w,z in V]]
 # D mass D and coordinates from e cap9: max d=4, upper squares greedy.
 dmax=(D//4)*16+(D%4)**2
 # C count maximum floor(min(L,T)/2), min count no other constraint.
 cpoint=min(L,T)//2;cmax=(C//cpoint)*cpoint*cpoint+(C%cpoint)**2
 g += [512*cap-E*E,512*dmax-D*D,L*D,512*cmax-C*C]
 H=np.array(G,float);hh=np.array(g,float);hs=np.maximum(np.max(abs(H),axis=1),abs(hh));hs[hs==0]=1
 for a0,b0,s0,d0,c0 in product((0,1),(0,1),(0,1),range(min(4,D)+1),range(min(cpoint,C)+1)):
  # e0=s0+2d0; x/y/u/v/w first moments; cross T*S parity at 0
  e0=s0+2*d0
  if e0>9:continue
  M=[[1]*len(V),[x*x for x,y,u,v,w,z in V],[y*y for x,y,u,v,w,z in V],[u*u for x,y,u,v,w,z in V]]
  rhs=[511,512*B-B*B,512*T-T*T,512*L-L*L]
  for ix,z0 in enumerate([a0,b0,s0,d0,c0,e0]):
   M.append([q[ix]for q in V]);rhs.append(512*z0-sizes[ix])
  if not zero:M.append([int(x%4==B%4)for x,y,u,v,w,z in V]);rhs.append(255)
  F=np.array(M,float);f=np.array(rhs,float);fs=np.maximum(np.max(abs(F),axis=1),abs(f));fs[fs==0]=1
  r=linprog(np.zeros(len(V)),A_eq=F/fs[:,None],b_eq=f/fs,A_ub=H/hs[:,None],b_ub=hh/hs,bounds=(0,None),method='highs')
  if r.success:print('FEASIBLE',L,zero,a0,b0,s0,d0,c0,flush=True);return True
 print('ALL INFEASIBLE',L,zero,flush=True);return False
for L in range(18,37,2):run(L,True)
