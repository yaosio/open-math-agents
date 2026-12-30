"""Two-block Delsarte relaxation for fixed 4D projected supports.
Hidden two trits complete a length6 distance3 code. Exact square
orientation forces both distance-two diagonals to differ in exactly
one hidden coordinate. Degree3/4 neighbor palettes give more E21 lower
bound; deg2..4 gives upper bound. Any LP exclusion requires integer
Farkas replay, and a dual ray is a reusable linear profile inequality.
"""
import sys,itertools as I,json,math
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog
F=np.array(list(I.product(range(3),repeat=4)));D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
C=lambda n,k:math.comb(n,k) if 0<=k<=n else 0
K=lambda n,k,d:sum((-1)**a*2**(k-a)*C(d,a)*C(n-d,k-a) for a in range(k+1))
V=[(i,j) for i in range(1,5) for j in range(3) if i+j>=3];assert len(V)==9
A=[];b0=[]
for a in range(5):
 for b in range(3):
  if a==b==0:continue
  A.append([-2*K(4,a,i)*K(2,b,j) for i,j in V]);b0.append(K(4,a,0)*K(2,b,0))
r=[0]*len(V);r[V.index((2,1))]=-1;A.append(r);A.append([-x for x in r])
A=np.array(A,dtype=np.int64);E=np.array([[int(i==u) for i,j in V] for u in range(1,5)],dtype=np.int64)
def profile(P):
 d=D[np.ix_(P,P)];p=[int(np.sum(d==k)//2) for k in range(1,5)]
 g=(d==1).astype(np.int16);co=g@g;de=g.sum(axis=1);assert np.max(de)<=4
 two=int(np.sum((d==2)&(co==2))//2);zero=int(np.sum((d==2)&(co==0))//2)
 L=int(np.sum(de==3)*2+np.sum(de==4)*4)
 U=L+int(np.sum(de==2))
 lo=max(two,(L+1)//2,L-two);hi=zero+U-two
 return (len(P),*p,lo,hi)
def be(v):return np.r_[v[0]*np.array(b0,dtype=np.int64),-v[5],v[6]],np.array(v[1:5],dtype=np.int64)
def solve(v):
 b,e=be(v);r=linprog(np.zeros(9),A_ub=A,b_ub=b,A_eq=E,b_eq=e,bounds=(0,None),method='highs')
 return r.status
def dual(v):
 b,e=be(v);G=np.column_stack((A.T,E.T,-E.T));obj=np.r_[b,e,-e];H=np.vstack((-G,np.ones((1,G.shape[1]),np.int64)));rhs=np.r_[np.zeros(9),1]
 r=linprog(obj,A_ub=H,b_ub=rhs,bounds=(0,None),method='highs')
 if not r.success or r.fun>=-1e-8:return None
 q=[Fraction(float(x)).limit_denominator(1000000) for x in r.x];d=math.lcm(*(x.denominator for x in q));k=np.array([int(x*d) for x in q],dtype=object)
 assert all(x>=0 for x in k)
 if any(x<0 for x in np.asarray(G,dtype=object)@k):return None
 if int(np.asarray(obj,dtype=object)@k)>=0:return None
 # combine constant coefficient N, fixed prefix pair rows, lo/hi.
 y=k[:len(A)];z=k[len(A):len(A)+4]-k[len(A)+4:]
 q=[sum(int(x)*int(y[i]) for i,x in enumerate(b0)),*[int(x) for x in z],-int(y[-2]),int(y[-1])]
 g=math.gcd(*q);q=tuple(x//g for x in q);assert sum(a*b for a,b in zip(q,v))<0
 return dict(coeff=q,y=[int(x) for x in y],z=[int(x) for x in z],scale=d)
if __name__=='__main__':
 J=json.load(open(sys.argv[1]));classes=[]
 for l in open(sys.argv[2]):
  i,f,n,*P=map(int,l.split());classes.append((i,f,P))
 # First verify whether known checked UNSAT classes are cut. Then check
 # an equally sized random selection of previously tested SAT classes.
 C0={i:(f,P) for i,f,P in classes};seen=set();U=[]
 for z in J:
  i=z['id']
  if i in seen:continue
  seen.add(i);U.append((i,z['status'],z['verified'],profile(C0[i][1])))
 rng=np.random.default_rng(20261230);rng.shuffle(U);cuts=[];counts={}
 for i,st,ver,v in U[:int(sys.argv[3])]:
  if any(sum(a*b for a,b in zip(q['coeff'],v))<0 for q in cuts):r=2
  else:r=solve(v)
  counts[(st,r)]=counts.get((st,r),0)+1
  if r==2 and not any(sum(a*b for a,b in zip(q['coeff'],v))<0 for q in cuts):
   q=dual(v)
   if q is not None:cuts.append(q);print('new exact dual',len(cuts),q['coeff'],'class',i,'orig status',st,flush=True)
  if r==2 and st==10:raise AssertionError('known valid slice rejected')
 print('pilot counts',sorted(counts.items()),'exact reusable rays',len(cuts),flush=True)
 json.dump(cuts,open(sys.argv[4],'w'))
