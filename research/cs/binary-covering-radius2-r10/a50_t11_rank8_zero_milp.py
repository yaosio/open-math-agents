import numpy as np
from scipy.sparse import lil_matrix
from scipy.optimize import milp,Bounds,LinearConstraint
from itertools import product
from collections import Counter
import sys
p=lambda x:x.bit_count()&1
def build(a,b,ma,mb):
 U=(1<<a)-1;V=((1<<b)-1)<<a;N=a+b
 X=[x for x in range(1<<N)if p(x&U)==0 and p(x&V)==0]
 Y=sorted({min(y,y^U,y^V,y^U^V)for y in range(1<<N)})
 assert len(X)==len(Y)==256
 dd=Counter(min((1<<i)^(1<<j),((1<<i)^(1<<j))^U,((1<<i)^(1<<j))^V,((1<<i)^(1<<j))^U^V)for grp in (range(a),range(a,N))for i in grp for j in grp if i<j)
 fixed={}
 for off,w,m in [(0,a,ma),(a,b,mb)]:
  for i in range(w):
   for j in range(i+1,w):fixed[(1<<(off+i))^(1<<(off+j))]=-14 if i%2==0 and j==i+1 and i//2<m else 2
 basis={1^1<<i for i in range(1,a)}|{(1<<a)^(1<<i)for i in range(a+1,N)}
 sig=[]
 for x in X[1:]:
  k=min(x.bit_count(),11-x.bit_count());t=11-2*k;opts=[(u*u-2*t*t-46)//2 for u in range(2,17,4)if abs((u*u-2*t*t-46)//2)<=82]
  pairs=[((r+s)//2,(r-s)//2)for r,s in product(opts,opts)if (r+s-36)%4==0 and (r-s-128)%4==0 and abs(r+s)<=36 and abs(r-s)<=128]
  if x in fixed:pairs=[(u,v)for u,v in pairs if u==fixed[x]]
  if x in basis:pairs=[(u,v)for u,v in pairs if v>=0]
  assert pairs;sig.append((x,pairs))
 Nvar=512+sum(len(z)for _,z in sig);E=lil_matrix((2+3*255,Nvar),dtype=float);rhs=np.zeros(E.shape[0]);caps=np.array([0 if y==0 else min(18,20-2*dd[y])for y in Y]+[20]*256+[1]*(Nvar-512));E[0,:256]=1;E[1,256:512]=1;rhs[:2]=[18,64]
 off=512
 for i,(x,pairs)in enumerate(sig):
  j=2+3*i;signs=np.array([1-2*p(x&y)for y in Y]);E[j,:256]=signs;E[j+1,256:512]=signs;E[j+2,off:off+len(pairs)]=1;rhs[j+2]=1
  for k,(u,v)in enumerate(pairs):E[j,off+k]=-u;E[j+1,off+k]=-v
  off+=len(pairs)
 return E.tocsc(),rhs,caps,Y,sig
if __name__=='__main__':
 a,b,ma,mb=map(int,sys.argv[1:]);E,r,c,Y,sig=build(a,b,ma,mb)
 sol=milp(np.zeros(E.shape[1]),integrality=np.ones(E.shape[1]),bounds=Bounds(0,c),constraints=[LinearConstraint(E,r,r)],options={'time_limit':30,'mip_rel_gap':0})
 print(a,b,ma,mb,'status',sol.status,'vars',E.shape[1],flush=True)
 if sol.x is not None:
  x=np.rint(sol.x).astype(int);print('check exact',np.all(E@x==r),flush=True)
  if np.all(E@x==r):__import__('json').dump({'Y':Y,'R0':x[:256].tolist(),'R1':x[256:512].tolist()},open(f'a50-t11-rank8-zero-milp-witness-{a}-{b}-{ma}-{mb}.json','w'))
