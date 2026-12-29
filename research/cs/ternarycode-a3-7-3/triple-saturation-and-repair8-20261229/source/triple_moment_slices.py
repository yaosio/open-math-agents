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
  if mode.startswith('no') and a==b==c==0 and e==3:bounds[j]=(0,0)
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
 # Global cross-slice hole incidence for ordinary d3 triangles (1,1,1,e=1).
 j=T.index((1,1,1,1));total_trip=np.count_nonzero(idx==j);q=np.zeros(n);q[j]=100*total_trip/6;q[pi[3]]-=6*100*140;A.append(q);B.append(-3997)
 if mode=='no-saturated':
  # Existence-preserving split: if no 100-code with a triple exists,
  # every two-word triple completion has at least two selected blockers.
  i=int(np.where(np.all(F==np.array([1,1,1,0,0,0,0]),axis=1))[0][0]);w=np.array([2,2,2,0,0,0,0]);
  near=np.flatnonzero(np.count_nonzero(F!=w,axis=1)<3)
  q=np.bincount(idx[i,near],minlength=n).astype(float);q[pi[3]]-=2;A.append(-q);B.append(0)
  q[pi[3]]-=5;A.append(q);B.append(0)
 if mode=='no-saturated':
  Y=[z[0] for z in json.load(open('/tmp/a373-fourD-slice-types.json'))];m=len(Y);oldn=n;n+=m
  A=[np.pad(q,(0,m)) for q in A];E=[np.pad(q,(0,m)) for q in E];bounds += [(0,945)]*m
  q=np.zeros(n);q[oldn:]=1;E.append(q);R.append(945)
  for j,tot in ((0,3500),):
   q=np.zeros(n);q[oldn:]=[a[j] for a in Y];E.append(q);R.append(tot)
  for j,d,mul in ((1,3,4),(2,4,1)):
   q=np.zeros(n);q[oldn:]=[a[j] for a in Y];q[pi[d]]=-mul*50*size[d];E.append(q);R.append(0)
  for j,typ in [(3,(1,1,1,1)),(4,(0,1,1,2)),(5,(0,0,1,3)),(6,(0,0,0,4))]:
   k=T.index(typ);q=np.zeros(n);q[oldn:]=[a[j] for a in Y];q[k]=-100*np.count_nonzero(idx==k)/6;E.append(q);R.append(0)
 c=np.zeros(n);c[pi[3]]=1
 print('mode',mode,'orbits',n,'initial linear constraints',len(A),len(E),flush=True)
 # Exact local S2 congruence blocks: per coordinate basis |0>, |1>+|2>, |1>-|2>.
 # Different sign-coordinate subsets are orthogonal by the root stabilizer's independent S2 flips.
 # Fix first s sign coordinates; symmetry makes all other subsets of size s identical.
 from math import comb
 blocks=[]
 for s in range(8):
  k=7-s;size=1<<k;M=np.zeros((size,size,n),np.int64);Q=M.copy()
  for a in range(size):
   for b in range(size):
    x=(a&~b).bit_count();y=(b&~a).bit_count();h=(a&b).bit_count();factor=1<<(s+h+x+y)
    for e1 in range(s+1):
     for e2 in range(h+1):
      e0=e1+e2;v=factor*comb(s,e1)*comb(h,e2)*(-1 if e1%2 else 1);p=tuple(sorted((x,y,s+h-e0)))+(e0,)
      M[a,b,T.index(p)]+=v;Q[a,b,pi[x+y+e0]]+=v
  blocks += [(s,0,M),(s,1,Q-M)]
 t=time.monotonic();records=[];seen=set()
 for k in range(steps):
  r=linprog(c,A_ub=A,b_ub=B,A_eq=E,b_eq=R,bounds=bounds,method='highs',options={'dual_feasibility_tolerance':1e-8,'primal_feasibility_tolerance':1e-8})
  if not r.success:print('LP stop',k,r.status,r.message,flush=True);break
  x=r.x;added=0;mn=0
  for s,j,Q in blocks:
   Z=Q@x;ev,vec=np.linalg.eigh(Z);mn=min(mn,float(ev[0]))
   for i,val in enumerate(ev):
    if val>=-1e-6:break
    v=np.round(vec[:,i]*10000).astype(np.int64);q=np.einsum('i,ijv,j->v',v,Q,v,optimize=True)
    if q@x>=-1e-4:continue
    g=math.gcd(*map(int,q));q=q//max(g,1);qq=tuple(map(int,q))
    if qq in seen:continue
    seen.add(qq);A.append(-q.astype(float)/max(1,int(max(abs(q)))));B.append(0);records.append(dict(sign=s,matrix=j,coeff=q.tolist(),vec=v.tolist(),step=k));added+=1
  print(k,'E3 lower',100*140*x[pi[3]],'min eigen',mn,'added',added,'elapsed',time.monotonic()-t,flush=True)
  if k%5==0:json.dump(dict(types=T,cuts=records),open(f'/tmp/a373-triple-moment-slices-{mode}-cuts.json','w'))
  if not added:break
 json.dump(dict(types=T,cuts=records),open(f'/tmp/a373-triple-moment-slices-{mode}-cuts.json','w'))
if __name__=='__main__':lp(sys.argv[1],int(sys.argv[2]))
