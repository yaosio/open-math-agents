"""Phase hints only: normalize three actual 100-point sets having one
distance-two collision. No identities or assumptions added to the SAT
model. Set occupancy and arithmetic phases consistently with each hint.
"""
import numpy as np,sys,json,itertools
from math import comb
from pathlib import Path
d=json.load(open(sys.argv[1]));out=sys.argv[2];paths=sys.argv[3:]
F=np.array(list(itertools.product(range(3),repeat=7)),np.int8);pw=np.array([729,243,81,27,9,3,1])
TT=list(itertools.combinations(range(7),3))
def stats(A):
 marg=np.array([np.bincount(A[:,i],minlength=3) for i in range(7)])
 q=np.zeros((7,3),int);ct={}
 for T in TT:
  n=np.bincount(A[:,T]@np.array([9,3,1]),minlength=27);ct[T]=n
  for p,y in enumerate(itertools.product(range(3),repeat=3)):
   for j,i in enumerate(T):q[i,y[j]]+=max(0,int(n[p])-4)
 return marg,q,ct
lines=[]
for path in paths:
 ids=list(map(int,open(path).read().split()));assert len(ids)==100 and len(set(ids))==100
 A=F[sorted(ids)];D=np.count_nonzero(A[:,None,:]!=A[None,:,:],axis=2)
 bad=np.argwhere(np.triu(D<3,1));assert len(bad)==1
 marg,q,_=stats(A);ex=(marg-q-33).max(axis=1);e=int(np.argmax(ex))
 pairs=np.argwhere(np.triu(D==3,1));x,y=next(((x,y) for x,y in pairs if A[x,e]==A[y,e]),pairs[0])
 delta=(A[y]-A[x])%3;changed=[i for i in range(7) if delta[i] and i!=e];other=[i for i in range(7) if not delta[i] and i!=e]
 axes=changed+other+[e];assert len(axes)==7
 signs=np.where(delta==2,2,1);Z=(((A-A[x])%3)*signs%3)[:,axes]
 idxs=Z@pw;assert 0 in idxs and (1053 in idxs or 973 in idxs)
 S=set(int(a) for a in idxs);phase={x+1:(x in S) for x in range(2187)}
 by={}
 for T,y,u in d['occ']:
  T=tuple(T);y=tuple(y)
  if T not in by:by[T]={}
  n=int(np.all(Z[:,T]==y,axis=1).sum());by[T][y]=n
  for k,x in enumerate(u,1):
   lit=x if n>=k else -x
   if abs(lit)<=2188:
    if abs(lit)==2188:continue
   var=abs(lit);truth=lit>0
   if var in phase:assert phase[var]==truth
   phase[var]=truth
 def bits(u,val):
  for j,x in enumerate(u):
   if abs(x)==2188:continue
   lit=x if (val>>j)&1 else -x
   if abs(lit) in phase and phase[abs(lit)]!=(lit>0):
    # Near100 hint is intentionally inconsistent with hard distance;
    # don't overwrite already-consistent explicit/occupancy phase.
    continue
   phase[abs(lit)]=lit>0
 B={k:sum(comb(n,2) for T,ct in by.items() if len(T)==k for n in ct.values()) for k in (1,2,3,4)}
 for k,u in d['B'].items():bits(u,B[int(k)])
 R={T:sum((n-3)*(n-4)//2 for n in by[T].values()) for T in TT}
 for T,u in d['RT']:bits(u,R[tuple(T)])
 total=sum(R.values());assert total==B[3]-4830
 axis=[sum(n for T,n in R.items() if i in T) for i in range(7)]
 for key,val in [('Rb',total),('R2',total*total),('P2',sum(z*z for z in R.values())),('A2',sum(z*z for z in axis)),('J3',sum(comb(n,3) if n>=3 else 0 for T in TT for n in by[T].values())),('J4',sum(comb(n,4) if n>=4 else 0 for T in TT for n in by[T].values())),('F2',sum(((n-3)*(n-4)//2)**2 for T in TT for n in by[T].values()))]:bits(d[key],val)
 lits=[i if v else -i for i,v in sorted(phase.items())]
 print(path,'exception',e,'Astra residual maxima',ex.tolist(),'bad pair',bad.tolist(),'B3',B[3],'phases',len(lits),flush=True)
 lines.append(lits)
with open(out,'w') as f:
 for lits in lines:f.write(str(len(lits))+' '+' '.join(map(str,lits))+'\n')
