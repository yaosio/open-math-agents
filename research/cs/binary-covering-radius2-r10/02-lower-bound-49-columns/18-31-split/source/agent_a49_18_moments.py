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
 if rem==0:return 0 if odd>=18 else -10**9
 if rem+odd<18:return -10**9
 return max(x*x+maxsq(rem-x,x,odd+x%2)for x in range(min(hi,rem),0,-1))
cap=maxsq(E,10,0)
print('cap',cap)
def run(zero,U=13,deg=5):
 V=[(x,y,x*y)for x in range(-B,B+1,2)for y in range(-T,T+1,2)if y%4==T%4 and abs(x)+abs(y)<=U and abs(x*y)<=E and (not zero or x%4==B%4)]
 print('zero',zero,'types',len(V))
 G=[];g=[];desc=[]
 # Standard mixed MacWilliams degree <=deg on B,T,e.
 for i,j,k in product(range(deg+1),repeat=3):
  if i+j+k>deg:continue
  G.append([-K(B,i,(B-x)//2)*K(T,j,(T-y)//2)*K(E,k,(E-z)//2) for x,y,z in V]);g.append(comb(B,i)*comb(T,j)*comb(E,k));desc.append(('MW',i,j,k))
 G.append([z*z for x,y,z in V]);g.append(512*cap-E*E);desc.append(('energy',))
 # Conditional quotient moments for nonzero even-side XOR s.
 if not zero:
  # on ann(s), even B coefficient x≡2 mod4; use given m_B,m_T.
  pass
 H=np.array(G,float);hh=np.array(g,float);hs=np.maximum(np.max(abs(H),axis=1),abs(hh));hs[hs==0]=1
 outs=[]
 for a0,b0,e0 in product((0,1),(0,1),range(11)):
  for mB,mT in ([(0,0)]if zero else [(b,t)for b in range(10)for t in range(16)if b+t<=11]):
   M=[[1]*len(V),[x*x for x,y,z in V],[y*y for x,y,z in V],[x for x,y,z in V],[y for x,y,z in V],[z for x,y,z in V]];rhs=[511,512*B-B*B,512*T-T*T,512*a0-B,512*b0-T,512*e0-E]
   if not zero:
    M.extend([[int(x%4==2)for x,y,z in V],[x*x*int(x%4==2)for x,y,z in V],[y*y*int(x%4==2)for x,y,z in V]])
    rhs.extend([255,256*(B+2*mB)-B*B,256*(T+2*mT)-T*T])
   F=np.array(M,float);f=np.array(rhs,float);fs=np.maximum(np.max(abs(F),axis=1),abs(f));fs[fs==0]=1
   r=linprog(np.zeros(len(V)),A_eq=F/fs[:,None],b_eq=f/fs,A_ub=H/hs[:,None],b_ub=hh/hs,bounds=(0,None),method='highs')
   if r.success:
    print('FEASIBLE',a0,b0,e0,mB,mT);return
 print('ALL INFEASIBLE')
for z in [True,False]:run(z)
