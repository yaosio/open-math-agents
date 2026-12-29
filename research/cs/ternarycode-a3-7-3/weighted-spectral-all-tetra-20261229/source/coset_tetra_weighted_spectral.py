"""Try exact diagonal-weighted Fourier PSD certificates for all surviving
tetrahedral coset classes. LP proposes rational shifts; exact determinants
and integer occupancies independently certify a positive result."""
# import only definitions of normalized geometry
from pathlib import Path
s=Path(__file__).with_name('coset_tetra_verify.py').read_text();exec(s[:s.index('counts=np.array')])
from scipy.optimize import linprog
import math,json,time
def blocks(s):
 H=np.array([P[i] for i in s]).T;syn=W@H.T%3;L=W[np.all(syn==0,axis=1)];assert len(L)==81
 weights=[int(np.count_nonzero(v@H%3)) for v in [np.ones(3,dtype=int),*np.eye(3,dtype=int)]]
 lo=[19 if w<=5 else 0 for w in weights]
 C=np.array([(a,b,c,100-a-b-c) for a in range(lo[0],82) for b in range(lo[1],82) for c in range(lo[2],82) if lo[3]<=100-a-b-c<=81],dtype=np.int64)
 RR=np.array(sorted(rows(s)),dtype=int);C=C[np.all(C@RR.T<=81,axis=1)]
 bas=[];span={(0,)*7}
 for w in L:
  if tuple(w) not in span:
   bas.append(w);span={tuple((np.array(t)+d*w)%3) for t in span for d in range(3)}
  if len(span)==81:break
 coeff={tuple(v):u for u,v in zip(V4,V4@np.array(bas)%3)}
 rep=[W[np.flatnonzero(np.all(syn==a,axis=1))[0]] for a in T];shifts={}
 for i,j in product(range(4),repeat=2):
  Z=W[(D>=1)&(D<=2)&np.all(syn==(T[j]-T[i])%3,axis=1)]
  shifts[i,j]=[coeff[tuple((v+rep[i]-rep[j])%3)] for v in Z]
 Q=np.array([[len(shifts[i,j]) for j in range(4)] for i in range(4)])
 B=[]
 for a in V4[1:]:
  B.append([[(sum(x for x,y in vals),sum(y for x,y in vals)) for j in range(4) for vals in [[roots[int(a@u%3)] for u in shifts[i,j]]]] for i in range(4)])
 return C,Q,np.array(B,dtype=np.int64),weights
def run(s):
 C,Q,B,w=blocks(s);R=C*(81-C);N=np.einsum('ij,jk,ik->i',C,Q,C);Z=B[...,0]+B[...,1]*complex(-.5,math.sqrt(3)/2);assert np.max(np.abs(Z-Z.swapaxes(1,2).conj()))<1e-8
 A=np.column_stack([R,np.ones(len(C))]);b=N.astype(float)
 # maximize minimum residual m, d_i >=0; block PSD constraints iteratively.
 for it in range(80):
  p=linprog([0,0,0,0,-1],A_ub=A,b_ub=b,bounds=[(0,None)]*4+[(None,None)],method='highs')
  assert p.success;d=p.x[:4];E,V=np.linalg.eigh(Z+np.diag(d));new=[]
  for i in range(len(Z)):
   if E[i,0]<-1e-7:
    v=V[i,:,0];new.append((-abs(v)**2,-float((v.conj()@Z[i]@v).real)))
  if not new:break
  A=np.concatenate([A,np.array([list(x)+[0] for x,y in new])]);b=np.concatenate([b,[-y for x,y in new]])
 # Above new y = -v*Bv; inequality -|v|² d <= v*Bv = -y.
 den=10000;ds=[int(math.ceil(x*den+2)) for x in d];margin=int((den*N-R@np.array(ds)).min());mins=[10**40]*4
 exact=True
 for M in B:
  BB=[[(den*int(M[i,j,0])+(ds[i] if i==j else 0),den*int(M[i,j,1])) for j in range(4)] for i in range(4)]
  for k in range(1,5):
   x,y=det([r[:k] for r in BB[:k]]);assert y==0;mins[k-1]=min(mins[k-1],x);exact&=x>0
 print(s,'counts',len(C),'w',w,'iterations',it,'num',ds,'margin',margin,'PSD',exact,'numeric margin',p.x[-1],flush=True)
 return dict(s=s,weights=w,counts=len(C),Q=Q.tolist(),den=den,ds=ds,margin=margin,mins=mins,exact_psd=bool(exact),excluded=bool(exact and margin>0))
out=[]
for s in live:
 out.append(run(s));json.dump(out,open('/tmp/a373-coset-tetra-weighted-spectral.json','w'))
