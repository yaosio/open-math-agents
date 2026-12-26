"""Exploratory moment/LP feasibility for A49 19/30 cut.
Conditional on all Walsh magnitudes <= U.
No point-set enumeration. Numerical infeasibility is not proof."""
from math import comb
from itertools import product
import numpy as np
from scipy.optimize import linprog
def K(n,j,w):
 return sum((-1)**i*comb(w,i)*comb(n-w,j-i)
  for i in range(max(0,j-(n-w)),min(j,w)+1))
a,b,E=19,30,58
def run(U,samezero):
 V=[(x,y,x*y) for x in range(-a,a+1,2) for y in range(-b,b+1,2)
    if x%4==a%4 and abs(x)+abs(y)<=U and abs(x*y)<=E
    and (not samezero or y%4==b%4)]
 # weighted cross parity support >=26 and e<=10, max sum squares by partition.
 def maxsq(rem,hi,odd):
  if rem==0:return 0 if odd>=26 else -10000
  if rem+odd<26:return -10000
  return max(x*x+maxsq(rem-x,x,odd+x%2)for x in range(min(hi,rem),0,-1))
 from functools import lru_cache
 maxsq=lru_cache(None)(maxsq)
 cap=maxsq(E,10,0)
 print('U',U,'zero',samezero,'types',len(V),'cap',cap)
 G=[];g=[]
 # mixed MacWilliams constraints degree<=6 and all first moments
 for i,j,k in product(range(a+1),range(b+1),range(E+1)):
  if i+j+k>6:continue
  row=[-K(a,i,(a-x)//2)*K(b,j,(b-y)//2)*K(E,k,(E-z)//2) for x,y,z in V]
  rhs=comb(a,i)*comb(b,j)*comb(E,k)
  G.append(row);g.append(rhs)
 G.append([z*z for x,y,z in V]);g.append(512*cap-E*E)
 # Global centroid normalization means W_even=x+y or x-y signs dependent on s.
 # after translating odd side by its own XOR, full centroid is B's XOR s.
 # On annihilator of s, ambient signed W both x±y ≡ 1 mod4.
 # Odd side x always signed3 mod4; B has y 2mod4 on annihilator.
 # If nonzero s, impose exactly256 chars with y divisible4,
 # and conditional second moment sum determines m_B(s), m_T(s).
 for oa,ob,e0 in product((0,1),(0,1),range(11)):
  M=[[1]*len(V),[x*x for x,y,z in V],[y*y for x,y,z in V],
     [x for x,y,z in V],[y for x,y,z in V],[z for x,y,z in V]]
  rhs=[511,512*a-a*a,512*b-b*b,512*oa-a,512*ob-b,512*e0-E]
  if not samezero:
   M.append([int(y%4==0)for x,y,z in V]);rhs.append(256)
  H=np.array(G,float);h=np.array(g,float);F=np.array(M,float);f=np.array(rhs,float)
  hs=np.maximum(np.max(abs(H),axis=1),abs(h));hs[hs==0]=1
  fs=np.maximum(np.max(abs(F),axis=1),abs(f));fs[fs==0]=1
  r=linprog(np.zeros(len(V)),A_eq=F/fs[:,None],b_eq=f/fs,A_ub=H/hs[:,None],b_ub=h/hs,bounds=(0,None))
  if r.success:
   print('FEASIBLE',oa,ob,e0);return
 print('all infeasible')
for U in [11,13,15,17]:
 for z in [True,False]:run(U,z)
