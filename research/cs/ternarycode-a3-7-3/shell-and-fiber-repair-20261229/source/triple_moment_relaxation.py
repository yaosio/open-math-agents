"""Global symmetric 3-point moment relaxation for ternary A(7,3)>=100.
Conditional indicator PSD M1 and complement M2; cutting planes from negative eigenvectors
rounded to integer produce exact rational linear inequalities. A feasible relaxation is not a code.
"""
import numpy as np,json,time,sys,math
from itertools import product
from scipy.optimize import linprog
from scipy.sparse.linalg import eigsh
from collections import defaultdict
from pathlib import Path
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);N=len(F);wt=np.count_nonzero(F,axis=1)
def build_orbits():
 a=np.zeros((N,N),np.int8);b=a.copy();c=a.copy();e=a.copy()
 for j in range(7):
  u=F[:,j,None];v=F[None,:,j];a+=(u!=0)&(v==0);b+=(u==0)&(v!=0);c+=(u==v)&(u!=0);e+=(u!=0)&(v!=0)&(u!=v)
 S=np.sort(np.stack((a,b,c),axis=-1),axis=-1);key=((S[:,:,0].astype(np.int16)*8+S[:,:,1])*8+S[:,:,2])*8+e
 keys,idx=np.unique(key,return_inverse=True);idx=idx.reshape(N,N).astype(np.int16);types=[]
 for key in keys:
  q=int(key);e0=q%8;q//=8;c0=q%8;q//=8;b0=q%8;q//=8;a0=q%8
  types.append((a0,b0,c0,e0))
 # pair distance d is a+b+e, use separately coded pair index.
 D=(a+b+e).astype(np.int8)
 pi=[types.index((0,0,d,0)) for d in range(8)]
 return idx,types,pi,D
def lp(mode,steps):
 idx,T,pi,D=build_orbits();n=len(T);pair=np.array(pi,dtype=np.int16)[D];L=n
 A=[];B=[];E=[];R=[];bounds=[(0,1)]*n
 for j,(a,b,c,e) in enumerate(T):
  ds=[a+b+e,a+c+e,b+c+e]
  if any(0<d<3 for d in ds):bounds[j]=(0,0)
  if mode=='no' and a==b==c==0 and e==3:bounds[j]=(0,0)
  for d in set(ds):
   if j==pi[d]:continue
   q=np.zeros(n);q[j]=1;q[pi[d]]=-1;A.append(q);B.append(0)
 bounds[pi[0]]=(1,1)
 # exact size and row sum at every distance weight, using orbit counts.
 for d in range(8):
  i=int(np.flatnonzero(wt==d)[0]);q=np.bincount(idx[i],minlength=n).astype(float);q[pi[d]]-=100;E.append(q);R.append(0)
 # integer Fourier+marginal lower bounds on pair spectrum.
 def C(a,b):return math.comb(a,b) if 0<=b<=a else 0
 def K(k,i):return sum((-1)**j*2**(k-j)*C(i,j)*C(7-i,k-j) for j in range(k+1))
 size=[C(7,d)*2**d for d in range(8)]
 # S_k/M = sum_d size_d x_d K_k(d)
 for k in range(1,8):
  q=np.zeros(n)
  for d in range(8):q[pi[d]]=-size[d]*K(k,d)
  A.append(q);B.append(-K(k,0)/100)
 for k in range(1,5):
  p=3**k;u,r=divmod(100,p);s=(p-r)*u*u+r*(u+1)**2;ell=p*s-10000
  q=np.zeros(n)
  for d in range(8):q[pi[d]]=-size[d]*sum(C(7-j,k-j)*K(j,d) for j in range(1,k+1))
  A.append(q);B.append(-C(7,k)*ell/100)
 # Local first/second moment of neighbor counts.
 q=np.zeros(n);q[pi[3]]=-280;A.append(q);B.append(-2*769/100)
 coords=[F[:,i]!=0 for i in range(7)]
 for cap,mask in ((28,wt==3),(12,(wt==3)&coords[0]),(6,(wt==3)&(F[:,0]==1))):
  ids=np.flatnonzero(mask);q=np.bincount(idx[np.ix_(ids,ids)].ravel(),minlength=n).astype(float);q[pi[3]]-=cap*len(ids);A.append(q);B.append(0)
 # At most13 full triples per word.
 q=np.zeros(n);q[T.index((0,0,0,3))]=140;A.append(q);B.append(13)
 if mode=='m7':
  q=np.zeros(n);q[pi[3]]=280;A.append(q);B.append(16)
  ids=np.flatnonzero((wt==3)&coords[0]);q=np.bincount(idx[np.ix_(ids,ids)].ravel(),minlength=n).astype(float);q[pi[3]]-=7*len(ids);A.append(q);B.append(0)
 c=np.zeros(n);c[pi[3]]=1
 print('mode',mode,'orbits',n,'initial linear constraints',len(A),len(E),flush=True)
 # Precompute flattened orbit indices for exact integer quadratic form coefficients.
 ii=idx.ravel().astype(np.int32);pp=pair.ravel().astype(np.int32);t=time.monotonic();records=[]
 for k in range(steps):
  r=linprog(c,A_ub=A,b_ub=B,A_eq=E,b_eq=R,bounds=bounds,method='highs')
  if not r.success:print('LP stop',k,r.status,r.message,flush=True);break
  x=r.x;M=x[idx];Q=x[pair]-M;added=0;mins=[]
  for j,Z in enumerate((M,Q)):
   try:ev,vec=eigsh(Z,k=3,which='SA',tol=1e-5,maxiter=1000)
   except Exception as err:print('eigs fail',str(err),flush=True);continue
   mins.append(float(min(ev)))
   for i,val in enumerate(ev):
    if val>=-1e-6:continue
    v=np.round(vec[:,i]*10000).astype(np.int64);outer=np.multiply.outer(v,v).ravel()
    # int64 accumulation via np.add.at, avoids floating certificates.
    q=np.zeros(n,np.int64);np.add.at(q,ii,outer)
    if j==1:
     z=np.zeros(n,np.int64);np.add.at(z,pp,outer);q=z-q
    if q@x>=-1e-3:continue
    g=math.gcd(*map(int,q));q=q//max(g,1);A.append(-q.astype(float));B.append(0);records.append(dict(matrix=j,coeff=q.tolist(),vec=v.tolist(),step=k));added+=1
  print(k,'E3 lower',100*140*x[pi[3]],'eigen',mins,'added',added,'elapsed',time.monotonic()-t,flush=True)
  if k%5==0:json.dump(dict(types=T,cuts=records),open(f'/tmp/a373-triple-moment-{mode}-cuts.json','w'))
  if not added:break
 json.dump(dict(types=T,cuts=records),open(f'/tmp/a373-triple-moment-{mode}-cuts.json','w'))
if __name__=='__main__':lp(sys.argv[1],int(sys.argv[2]))
