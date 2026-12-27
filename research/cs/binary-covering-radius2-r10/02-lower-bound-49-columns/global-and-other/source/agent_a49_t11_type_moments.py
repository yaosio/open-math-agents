from math import comb
from itertools import product
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
@lru_cache(None)
def K(n,j,w):
 return sum((-1)**i*comb(w,i)*comb(n-w,j-i) for i in range(max(0,j-(n-w)),min(j,w)+1))
def run(l,U=13,deg=5):
 n=11-l;C=[(c,d)for c in range(0,l+1,2)for d in range(n+1)if 1<=c+d<=5];V=[]
 for c,d in C:
  x=11-2*(c+d)
  for y in range(-27,28,2):
   w=2*x+y
   if abs(w)>U:continue
   tmp=111+2*x*x-w*w
   if tmp%4:continue
   j=tmp//4
   if 0<=j<=33:V.append((c,d,y,j))
 M=[[int(c==a and d==b)for c,d,y,j in V]for a,b in C];rhs=[comb(l,a)*comb(n,b)for a,b in C]
 M += [[y*y for c,d,y,j in V],[(11-2*(c+d))*y for c,d,y,j in V],[j for c,d,y,j in V]]
 rhs += [512*27-27**2,-11*27,256*33]
 G=[];g=[]
 # joint MacWilliams on affine code D_R,D_O,S plus linear code R.
 # For each affine character (two orientations), R weight unchanged.
 for a,b,s,r in product(range(deg+1),repeat=4):
  if a+b+s+r>deg:continue
  if (a+b+s)%2:continue # cancel opposite orientations
  G.append([-K(l,a,c)*K(n,b,d)*K(27,s,(27-y)//2)*K(33,r,j)for c,d,y,j in V]);g.append(comb(l,a)*comb(n,b)*comb(27,s)*comb(33,r))
 H=np.array(G,float);h=np.array(g,float);F=np.array(M,float);f=np.array(rhs,float)
 hs=np.maximum(np.max(abs(H),axis=1),abs(h));hs[hs==0]=1
 fs=np.maximum(np.max(abs(F),axis=1),abs(f));fs[fs==0]=1
 res=linprog(np.zeros(len(V)),A_eq=F/fs[:,None],b_eq=f/fs,A_ub=H/hs[:,None],b_ub=h/hs,bounds=(0,None),method='highs')
 print(l,len(V),res.message)
 if res.success:print([(v,round(z,2))for v,z in zip(V,res.x)if z>1e-5])
for l in [4,6,8,10]:run(l)
