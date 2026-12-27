from itertools import product
from collections import defaultdict,Counter
from scipy.optimize import milp,linprog,Bounds,LinearConstraint
import numpy as np
N=11;MASK=(1<<N)-1
def p(x):return x.bit_count()%2
def canon(x,t):return min(x,x^t)
def build(w,a,b):
 z=11-w;rel=((1<<w)-1)<<z;gam=((1<<a)-1)|(((1<<b)-1)<<z);assert p(gam)==0
 groups=[((1<<a)-1),(((1<<(z-a))-1)<<a),(((1<<b)-1)<<z),(((1<<(w-b))-1)<<(z+b))]
 X=sorted({canon(x,MASK)for x in range(2048)if not p(x&rel)})
 Y=sorted({canon(y,rel)for y in range(2048)if not p(y)})
 assert len(X)==len(Y)==512
 def key(x,t):
  h=lambda z:tuple((z&g).bit_count()for g in groups)
  return min(h(x),h(x^t))
 xs=defaultdict(list);ys=defaultdict(list)
 for x in X:xs[key(x,MASK)].append(x)
 for y in Y:ys[key(y,rel)].append(y)
 XX=list(xs.values());YY=list(ys.values());A=len(YY)
 # D-D projected unordered pair multiplicity on the quotient dual.
 dd=Counter(canon((1<<i)^(1<<j),rel)for i in range(11)for j in range(i+1,11))
 caps=[len(Y)*(0 if Y[0]==0 else 20-2*dd[Y[0]])for Y in YY]
 eq=[([1]*A,82)];v=[]
 for X in XX:
  x=X[0];k=min(x.bit_count(),11-x.bit_count());t=11-2*k;gamma=p(x&gam)
  opts=[(u*u-2*t*t-46)//2 for u in range(17)if u%4==(0 if gamma else 2)and abs((u*u-2*t*t-46)//2)<=82]if x else [82]
  # invariant coefficient for each dual orbit; verify all points are equal
  row=[]
  for Y in YY:
   v0=sum(1-2*p(z&Y[0])for z in X)
   assert all(sum(1-2*p(z&y)for z in X)==v0 for y in Y)
   row.append(v0)
  v.append((row,opts,len(X)))
 E=np.zeros((1+2*len(v),A+sum(len(x[1])for x in v)),dtype=np.int64);B=np.zeros(len(E),dtype=np.int64)
 E[0,:A]=1;B[0]=82;ix=A
 for i,(row,opts,n) in enumerate(v):
  E[2*i+1,ix:ix+len(opts)]=1;B[2*i+1]=n
  E[2*i+2,:A]=row;E[2*i+2,ix:ix+len(opts)]=-np.array(opts);ix+=len(opts);caps+=([n]*len(opts))
 return E,B,caps,A,len(XX),len(YY)
if __name__=='__main__':
 for w in (4,6,8,10):
  z=11-w
  for a,b in product(range(z+1),range(w//2+1)):
   if (a+b)%2:continue
   E,B,caps,A,nx,ny=build(w,a,b);sc=np.maximum(1,np.max(abs(E),axis=1))
   lp=linprog(np.zeros(E.shape[1]),A_eq=E/sc[:,None],b_eq=B/sc,bounds=list(zip(np.zeros(len(caps)),caps)),method='highs')
   if not lp.success:print(w,a,b,'LP',lp.status,nx,ny,flush=True);continue
   sol=milp(np.zeros(E.shape[1]),integrality=np.ones(E.shape[1]),bounds=Bounds(0,caps),constraints=[LinearConstraint(E/sc[:,None],B/sc,B/sc)],options={'time_limit':2})
   if sol.x is not None:
    x=np.rint(sol.x).astype(int);assert np.all(E@x==B)and np.all(x>=0)and np.all(x<=caps)
    print(w,a,b,'integer feasible',nx,ny,flush=True)
   else:print(w,a,b,'MILP',sol.status,nx,ny,flush=True)
