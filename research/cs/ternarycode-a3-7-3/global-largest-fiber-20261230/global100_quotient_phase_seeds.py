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
for ipath,path in enumerate(paths):
 ids=list(map(int,open(path).read().split()));assert len(ids)==100 and len(set(ids))==100
 A=F[sorted(ids)];D=np.count_nonzero(A[:,None,:]!=A[None,:,:],axis=2)
 bad=np.argwhere(np.triu(D<3,1));assert len(bad)==1
 marg,q,_=stats(A);ex=(marg-q-33).max(axis=1);e=int(np.argmax(ex))
 # Choose an actual high cell in the near code with a valid 5-subset
 # containing a D3 pair. Normalize it with the audited anchor geometry.
 found=None
 for T in TT:
  val=A[:,T]@np.array([9,3,1])
  for qv in range(27):
   members=np.flatnonzero(val==qv)
   if len(members)<5:continue
   for sub in itertools.combinations(members,5):
    if np.any(np.triu(D[np.ix_(sub,sub)]<3,1)):continue
    for x,y in itertools.combinations(sub,2):
     if D[x,y]!=3:continue
     delta=(A[y]-A[x])%3
     if ex.max()<=0:
      goal=ipath%3
      if goal==0:e=next(i for i in range(7) if i not in T and not delta[i])
      elif goal==1:e=T[0]
      else:e=next(i for i in range(7) if delta[i])
     changed=[i for i in range(7) if delta[i] and i!=e]
     rem=[i for i in range(7) if i not in T and not delta[i]]
     assert len(rem)==1;u=rem[0]
     if e in T:axes=changed+[i for i in T if i!=e]+[u,e];Tnew=(3,4,6)
     elif e in changed or delta[e]:axes=changed+list(T)+[u,e];Tnew=(2,3,4)
     else:assert e==u;axes=changed+list(T)+[e];Tnew=(3,4,5)
     assert len(axes)==7 and len(set(axes))==7
     signs=np.where(delta==2,2,1);Z=(((A-A[x])%3)*signs%3)[:,axes];free=[i for i in range(7) if i not in Tnew]
     anchor=tuple(Z[y,free]);best=None;bestZ=None
     for perm in itertools.permutations(range(4)):
      if tuple(anchor[j] for j in perm)!=anchor or (6 in free and perm[free.index(6)]!=free.index(6)):continue
      for flip in itertools.product(*[(0,1) if a==0 else (0,) for a in anchor]):
       B=Z.copy()
       for j in range(4):B[:,free[j]]=(-Z[:,free[perm[j]]])%3 if flip[j] else Z[:,free[perm[j]]]
       sig=tuple(sorted(tuple(w) for w in B[list(sub)]))
       if best is None or sig<best:best=sig;bestZ=B
     found=(bestZ,Tnew,best);break
    if found:break
   if found:break
  if found:break
 if not found:raise ValueError('no compatible high fiber in near seed')
 Z,Tnew,seed=found
 # Map this normalized 5-set to its retained *full* isometry orbit rep,
 # preserving exceptional coordinate6 but allowed to choose new root/pair.
 repmeta=json.load(open('scratch-cache/global100-high-fiber-anchor-delta.cnf.meta'));quot=json.load(open('scratch-cache/global100-anchor-full-quotient.cnf.meta'))
 from_idx=next(i for i,(T,aa,ww) in enumerate(repmeta['reps']) if tuple(T)==Tnew and tuple(sorted(tuple(w) for w in ww))==seed)
 to_idx=next(group[0] for group in quot['classes'] if from_idx in group)
 T2,a2,A2=repmeta['reps'][to_idx];T2=tuple(T2)
 free1=tuple(i for i in range(7) if i not in Tnew);free2=tuple(i for i in range(7) if i not in T2)
 goal=tuple(sorted(tuple(w) for w in A2));src=np.array(seed,dtype=np.int8);dest=None
 for fp in itertools.permutations(free1):
  if 6 in free2 and fp[free2.index(6)]!=6:continue
  fixed1=list(Tnew);fixed2=list(T2)
  if 6 in fixed1:
   permfixed=[6 if i==6 else next(iter([j for j in fixed1 if j!=6 and j not in []])) for i in fixed2] if False else None
   I=[j for j in fixed1 if j!=6];J=[j for j in fixed2 if j!=6];fixmap=dict(zip(J,I));fixmap[6]=6
  else:fixmap=dict(zip(fixed2,fixed1))
  perm=np.zeros(7,np.int64)
  for i,j in zip(free2,fp):perm[i]=j
  for i,j in fixmap.items():perm[i]=j
  assert perm[6]==6 and len(set(perm.tolist()))==7
  for root in src:
   U=(src-root)%3
   for sig in itertools.product((1,2),repeat=4):
    sign=np.ones(7,np.int8);sign[list(free2)]=sig
    test=(U[:,perm]*sign)%3
    if tuple(sorted(tuple(w) for w in test))==goal:
     dest=(((Z-root)%3)[:,perm]*sign)%3;break
   if dest is not None:break
  if dest is not None:break
 assert dest is not None
 Z=dest;Tnew=T2;idxs=Z@pw
 assert 0 in idxs and (1053 in idxs or 973 in idxs)
 print('retained anchor orbit',from_idx,'->',to_idx,'fixed triple',Tnew,flush=True)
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
 repmeta=json.load(open('scratch-cache/global100-high-fiber-anchor-delta.cnf.meta'))
 base_nv=repmeta['nv']-len(repmeta['reps'])-1
 hits=[]
 for k,(T,a,words) in enumerate(repmeta['reps']):
  ok=k in quot['keep'] and all(int(np.array(w)@pw) in S for w in words)
  if ok:hits.append(k)
  phase[base_nv+2+k]=ok
 assert hits,hits
 lits=[i if v else -i for i,v in sorted(phase.items())]
 print(path,'exception',e,'Astra residual maxima',ex.tolist(),'bad pair',bad.tolist(),'B3',B[3],'phases',len(lits),flush=True)
 lines.append(lits)
with open(out,'w') as f:
 for lits in lines:f.write(str(len(lits))+' '+' '.join(map(str,lits))+'\n')
