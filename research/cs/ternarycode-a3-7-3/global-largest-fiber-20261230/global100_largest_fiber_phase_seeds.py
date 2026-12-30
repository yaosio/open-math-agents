"""Align known near100 witnesses to maximal-fiber anchor orbits. Each
witness has one distance-two conflict; phase hints never constrain solver.
"""
import json,itertools,sys,numpy as np
from math import comb
from pathlib import Path
mapping=json.load(open(sys.argv[1]));anchor=json.load(open(sys.argv[2]));out=sys.argv[3]
F=np.array(list(itertools.product(range(3),repeat=7)),np.int8);pw=np.array([729,243,81,27,9,3,1],np.int64);dw=np.array([27,9,3,1],np.int64)
TT=list(itertools.combinations(range(7),3));perms=list(itertools.permutations(range(4)));signs=np.array(list(itertools.product((1,2),repeat=4)),np.int8)
def key(A,mark):
 H=len(A);ps=np.array([p for p in perms if mark<0 or p[3]==mark])
 Z=(A[None,:,:]-A[:,None,:])%3
 # roots x permutations x signs x words x 4
 X=(Z[:,None,None,:, :][:,:,:, :, ps] if False else None)
 Z=Z[:,ps] if False else np.stack([Z[:,:,p] for p in ps],axis=1)
 Z=(Z[:,:,None,:,:]*signs[None,None,:,None,:])%3
 ids=np.sort(Z@dw,axis=-1)
 pw2=np.array([81**i for i in range(H-1,-1,-1)],np.int64)
 return H,mark>=0,int((ids@pw2).min())
target={}
for idx,(sel,H,T,a,words) in enumerate(anchor['reps']):
 fr=[i for i in range(7) if i not in T];W=np.array(words,np.int8);mark=fr.index(6) if 6 in fr else -1
 k=key(W[:,fr],mark);assert k not in target;target[k]=idx
def phase(Z,idx):
 ids=Z@pw;S=set(int(i) for i in ids);phase={x+1:x in S for x in range(2187)};by={}
 for T,y,u in mapping['occ']:
  T=tuple(T);y=tuple(y);n=int(np.all(Z[:,T]==y,axis=1).sum());by.setdefault(T,{})[y]=n
  for j,x in enumerate(u,1):
   lit=x if n>=j else -x
   if abs(lit)==2188:continue
   if abs(lit) in phase:assert phase[abs(lit)]==(lit>0)
   phase[abs(lit)]=lit>0
 def bits(u,z):
  for j,x in enumerate(u):
   if abs(x)==2188:continue
   lit=x if z>>j&1 else -x
   if abs(lit) in phase and phase[abs(lit)]!=(lit>0):continue
   phase[abs(lit)]=lit>0
 B={k:sum(comb(n,2) for T,c in by.items() if len(T)==k for n in c.values()) for k in (1,2,3,4)}
 for k,u in mapping['B'].items():bits(u,B[int(k)])
 R={T:sum((n-3)*(n-4)//2 for n in by[T].values()) for T in TT}
 for T,u in mapping['RT']:bits(u,R[tuple(T)])
 total=sum(R.values());assert total==B[3]-4830
 r=[sum(n for T,n in R.items() if i in T) for i in range(7)]
 for k,z in [('Rb',total),('R2',total*total),('P2',sum(z*z for z in R.values())),('A2',sum(z*z for z in r)),('J3',sum(comb(n,3) if n>=3 else 0 for T in TT for n in by[T].values())),('J4',sum(comb(n,4) if n>=4 else 0 for T in TT for n in by[T].values())),('F2',sum(((n-3)*(n-4)//2)**2 for T in TT for n in by[T].values()))]:bits(mapping[k],z)
 for i,(sel,H,T,a,W) in enumerate(anchor['reps']):phase[sel]=(i==idx)
 return [i if q else -i for i,q in sorted(phase.items())]
def align(A,T,rows,e,idx):
 sel,H,T2,a2,W2=anchor['reps'][idx];fr=[i for i in range(7) if i not in T];fr2=[i for i in range(7) if i not in T2];B=np.array(W2,np.int8);goal=tuple(sorted(tuple(w) for w in W2))
 for fp in itertools.permutations(fr):
  if 6 in fr2 and fp[fr2.index(6)]!=e:continue
  if 6 in T2:
   U=[i for i in T if i!=e];J=[i for i in T2 if i!=6];mapping0=dict(zip(J,U));mapping0[6]=e
  else:mapping0=dict(zip(T2,T))
  pm=np.zeros(7,np.int64)
  for i,j in zip(fr2,fp):pm[i]=j
  for i,j in mapping0.items():pm[i]=j
  if pm[6]!=e:continue
  for root in rows:
   Z=(rows-root)%3
   for sign in signs:
    sg=np.ones(7,np.int8);sg[fr2]=sign
    if tuple(sorted(tuple(w) for w in (Z[:,pm]*sg)%3))==goal:return (((A-root)%3)[:,pm]*sg)%3
 raise AssertionError('orbit match but no alignment')
found={};seeds=[]
for src in sys.argv[4:]:
 for ids in json.load(open(src)):
  A=F[list(ids)]
  D=np.count_nonzero(A[:,None,:]!=A[None,:,:],axis=2);bad=np.argwhere(np.triu(D<3,1))
  if len(bad)!=1:continue
  xx,yy=bad[0];H=0;cells=[]
  for T in TT:
   val=A[:,T]@np.array([9,3,1])
   for n in set(val.tolist()):
    members=np.flatnonzero(val==n);h=len(members)
    if h<H or (xx in members and yy in members):continue
    if h>H:H=h;cells=[]
    cells.append((T,members))
  if H<5:continue
  for T,inds in cells:
   fr=[i for i in range(7) if i not in T];rows=A[inds]
   for e in [T[0],*fr]:
    k=key(rows[:,fr],fr.index(e) if e in fr else -1)
    if k not in target:continue
    idx=target[k]
    if idx in found:continue
    Z=align(A,T,rows,e,idx);p=phase(Z,idx);found[idx]=len(seeds);seeds.append(p)
    print('phase matches largest anchor',idx,'H',H,'seed',len(seeds)-1,'hints',len(p),flush=True)
  if sum(anchor['reps'][i][1]<=6 for i in found)==sum(z[1]<=6 for z in anchor['reps']):break
with open(out,'w') as f:
 for p in seeds:f.write(str(len(p))+' '+' '.join(map(str,p))+'\n')
print('covered anchors',len(found),'of',len(anchor['reps']),'types',sorted(found),'seeds',len(seeds),flush=True)
json.dump(found,open(out+'.meta','w'))
