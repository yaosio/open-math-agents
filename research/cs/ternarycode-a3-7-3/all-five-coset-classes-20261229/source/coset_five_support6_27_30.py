"""Exact high plane-section refinement across six restricted support6
families. Uses exhaustive independently checked size10 zero-sum5 catalog."""
import numpy as np,json
from pathlib import Path
from collections import Counter
from itertools import combinations,product
F=list(product(range(3),repeat=3))
def norm(v):return tuple(x*next(y for y in v if y)%3 for x in v)
P=sorted({norm(v) for v in F if any(v)})
S={148:(0,4,5,7,9,11,12),149:(0,4,5,8,9,10,12),164:(2,4,5,7,9,11,12),166:(2,4,5,8,9,10,12),167:(2,4,6,8,9,10,11),168:(2,5,6,7,9,10,11)}
U={(0,0),(1,0),(0,1),(1,1)}
W5=np.array(list(product(range(3),repeat=5)),dtype=np.int8);PW=3**np.arange(4,-1,-1)
Z0=np.array([[int(x,3) for x in l.split()] for l in Path('/tmp/a373-zero5-10.txt').read_text().splitlines()],dtype=int);assert Z0.shape==(24300,10)
Z=[(W5[Z0]+np.array([u,0,0,0,0]))%3@PW for u in range(3)]
D=np.count_nonzero(W5[:,None]!=W5[None,:],axis=2)
def cliques(A,k):
 adj=[sum(1<<j for j,y in enumerate(A) if D[x,y]>=3) for x in A];O=[]
 def dfs(P,k,S):
  if k==0:O.append(tuple(A[i] for i in S));return
  while P.bit_count()>=k:
   b=P&-P;v=b.bit_length()-1;P^=b;dfs(P&adj[v],k-1,S+[v])
 dfs((1<<len(A))-1,k,[]);return np.array(O,dtype=int).reshape(-1,k)
bits=np.zeros((243,4),dtype=np.uint64)
for x in range(243):bits[x,x//64]=np.uint64(1)<<np.uint64(x%64)
bad=np.array([np.bitwise_or.reduce(bits[D[x]<2],axis=0) for x in range(243)])
def compatible(L,R):
 a=np.bitwise_or.reduce(bad[L],axis=1);b=np.bitwise_or.reduce(bits[R],axis=1);O=np.empty((len(L),len(R)),dtype=bool)
 for i in range(0,len(L),64):O[i:i+64]=~np.any((a[i:i+64,None,:]&b[None,:,:])!=0,axis=2)
 return O
results=[]
for r,s in S.items():
 H=np.array([P[i] for i in s]).T;free=int(np.flatnonzero(H[0]==0)[0]);T=np.delete(H,free,axis=1)
 V=np.array(list(product(range(3),repeat=6)),dtype=np.int8);syn=V@T.T%3
 pool0=V[[tuple(a) in {(0,*b) for b in U} for a in syn]];out=V[np.all(syn==[1,0,0],axis=1)];assert len(pool0)==108 and len(out)==27
 pools=[];PL=[];NL=[];outm=[]
 for v in range(3):
  pool=pool0[pool0[:,0]==v,1:]@PW;pools.append(pool);ok=np.zeros(243,bool);ok[pool]=1;L=Z[-v%3][np.all(ok[Z[-v%3]],axis=1)];PL.append(L);NL.append(cliques(pool,9))
  Vv=np.insert(W5,0,v,axis=1);outm.append((np.count_nonzero(Vv[:,None]!=out[None,:],axis=2)>=3)@(1<<np.arange(27,dtype=np.int64)))
 assert list(map(len,PL))==[117]*3 and list(map(len,NL))==[1894]*3
 def mask(v,L):
  m=(1<<27)-1
  for x in L:m&=int(outm[v][x])
  return m
 hist={28:Counter(),29:Counter(),30:Counter()}
 for v in range(3):
  a,b=[x for x in range(3) if x!=v];ab=compatible(PL[a],PL[b]);assert ab.sum()==9
  for p,q in zip(*np.nonzero(ab)):
   L,R=PL[a][p],PL[b][q];A=pools[v];A=A[np.all(D[A[:,None],L[None,:]]>=2,axis=1)&np.all(D[A[:,None],R[None,:]]>=2,axis=1)];assert len(A)==16
   base=mask(a,L)&mask(b,R)
   for k in (8,9,10):
    if k==10 and v!=0:continue
    for K in cliques(A,k):hist[k+20][(base&mask(v,K)).bit_count()]+=1
 for a in range(3):
  b,c=[x for x in range(3) if x!=a];ab=compatible(PL[a],NL[b]);ac=compatible(PL[a],NL[c]);bc=compatible(NL[b],NL[c])
  for p,q in zip(*np.nonzero(ab)):
   base=mask(a,PL[a][p])&mask(b,NL[b][q])
   for z in np.flatnonzero(ac[p]&bc[q]):hist[28][(base&mask(c,NL[c][z])).bit_count()]+=1
 assert [sum(hist[k].values()) for k in [28,29,30]]==[4077,270,9]
 print(r,hist,flush=True)
 assert [max(hist[k]) for k in [28,29,30]]==([1,0,0] if r in [148,164,168] else [4,3,3])
 pm=[np.array([mask(v,L) for L in PL[v]],dtype=np.int64) for v in range(3)];nm=[np.array([mask(v,L) for L in NL[v]],dtype=np.int64) for v in range(3)]
 pat={};paircounts=Counter()
 for kind,k2,k3 in [('10+10+7',10,7),('10+9+8',9,8)]:
  hi=-1
  for v in range(3):
   other=[x for x in range(3) if x!=v]
   for a,b in ([tuple(other)] if k2==10 else [tuple(other),tuple(other[::-1])]):
    L,R=PL[a],PL[b] if k2==10 else NL[b];mR=pm[b] if k2==10 else nm[b]
    for p,q in zip(*np.nonzero(compatible(L,R))):
     paircounts[kind]+=1;base=int(pm[a][p]&mR[q])
     if base.bit_count()<=hi:continue
     A=pools[v];A=A[np.all(D[A[:,None],L[p][None,:]]>=2,axis=1)&np.all(D[A[:,None],R[q][None,:]]>=2,axis=1)]
     for K in cliques(A,k3):hi=max(hi,(base&mask(v,K)).bit_count())
  pat[kind]=hi
 ab=compatible(NL[0],NL[1]);ac=compatible(NL[0],NL[2]);bc=compatible(NL[1],NL[2]);hi=-1
 for p,q in zip(*np.nonzero(ab)):
  paircounts['9+9+9']+=1;base=int(nm[0][p]&nm[1][q])
  if base.bit_count()<=hi:continue
  for z in np.flatnonzero(ac[p]&bc[q]):hi=max(hi,(base&int(nm[2][z])).bit_count())
 pat['9+9+9']=hi
 assert list(paircounts.values())==[27,702,4746]
 assert max(pat.values())==(1 if r in [148,164,168] else 4)
 print(r,'p27 maxima',pat,flush=True)
 results.append(dict(i=r,hist={k:dict(v) for k,v in hist.items()},p27=pat,paircounts=dict(paircounts),plane_cap=82 if r in [148,164,168] else 86))
 json.dump(results,open('/tmp/a373-coset-five-support6-27-30.json','w'))
