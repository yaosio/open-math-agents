"""Tiny, support-specific exhaustive n=8 second-weight control.
Uses exact int64 Q moments and graph autom witnesses, no general graph atlas."""
from itertools import combinations,permutations,product
from collections import Counter
import numpy as np
from pathlib import Path
H=np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]],dtype=np.int64)
T={1,2,3,4,8,12}
def xor(a):
 v=0
 for i in a:v^=i
 return v
def span(a):
 S={0}
 for x in a:S|={s^x for s in tuple(S)}
 return S
def ann(Q):return all(sum((t^q)==u for t in T for q in Q)%2==0 for u in range(16))
def pword(x,p):return sum((x>>i&1)<<p[i] for i in range(len(p)))
def vec(x,n):return np.array([1-2*(x>>i&1) for i in range(n)],dtype=np.int64)
def qmat(n,mask):
 Q=np.zeros((n,n),dtype=np.int64)
 for j,(a,b) in enumerate(combinations(range(n),2)):Q[a,b]=Q[b,a]=1-2*(mask>>j&1)
 return Q
def kernel_sign(supp,n):
 # bipartite relations of opposite signs: any exterior vertex with exactly
 # two support neighbors forces opposite. For these tiny support shapes,
 # these constraints give a connected graph; check completions globally.
 S=set(supp);A={x:[] for x in S}
 for z in range(1<<n):
  nbr=[z^(1<<i) for i in range(n) if z^(1<<i) in S]
  if len(nbr)==2:a,b=nbr;A[a].append(b);A[b].append(a)
 a=min(S);f={a:1};todo=[a]
 while todo:
  x=todo.pop()
  for y in A[x]:
   if y in f:assert f[y]==-f[x]
   else:f[y]=-f[x];todo.append(y)
 assert len(f)==len(S) and all(sum(f.get(z^(1<<i),0) for i in range(n))==0 for z in range(1<<n))
 return f
def moments_ok(Q,Z):
 P=Q.copy()
 for j in range(1,8):
  v=np.sum((Z@P)*Z,axis=1)
  if np.any(v!=v[0]):return False
  P=P@Q
 return True
def opposite(Q,f,perms,groups):
 x0=min(f);n=len(Q)
 for p in perms:
  ss=Q[0]*Q[p[0],p];ss[0]=1
  if any(len(set(ss[list(g)]))>1 for g in groups):continue
  if np.array_equal(Q,Q[np.ix_(p,p)]*ss[:,None]*ss[None,:]):
   y=sum(1<<p[i] for i in range(n) if (x0>>i&1)^(ss[i]<0));assert y in f
   if f[y]!=f[x0]:return True
 return False
# one6: all allowed 6-group quotient geometries, gauge to balanced using
# exact ±1 dot products; full sign span cases have already been analytically excluded.
SS=set();R=0
for Q in combinations(range(16),6):
 if 0 not in Q or xor(Q)!=0 or len(span(Q))!=16 or not ann(Q):continue
 for tr in range(16):
  S=[x for x in range(64) if x.bit_count()%2==0 and xor(Q[i] for i in range(6) if x>>i&1)^tr in T]
  G=[g for g in range(64) if all((x^g).bit_count()==3 for x in S)]
  if not G:R+=1;continue
  assert len(G)==2
  SS.add(tuple(sorted(x^G[0] for x in S)))
print('one6 rank5 normalized sets',len(SS),'rank6',R)
P6=list(permutations(range(6)));reps=[]
while SS:
 S=min(SS);orb={tuple(sorted(pword(x,p) for x in S)) for p in P6};reps.append(S);SS-=orb
print('one6 support reps',len(reps))
for S in reps:
 f0=kernel_sign(S,6);F={((x<<2)|(3 if z else 0)):f0[x]*(-1 if z else 1) for x in S for z in range(2)}
 Z=np.array([vec(x,8) for x in F]);E=np.array([vec(x,6) for x in S]);p0=[p for p in P6 if all(pword(x,p) in S for x in S)]
 perms=[tuple([a,1-a]+[2+i for i in p]) for a in range(2) for p in p0];count=Counter()
 for mask in range(1<<15):
  I=qmat(6,mask);v=np.sum((E@I)*E,axis=1)
  if np.any(v!=v[0]):continue
  count['interior']+=1
  for eps in (-1,1):
   for op in range(66):
    u=np.full(6,1 if op else -1,dtype=np.int64) if op<2 else vec(op-2,6)
    w=u if op<2 else -u
    Q=np.zeros((8,8),dtype=np.int64);Q[0,1]=Q[1,0]=eps;Q[2:,2:]=I;Q[0,2:]=Q[2:,0]=u;Q[1,2:]=Q[2:,1]=w
    if not moments_ok(Q,Z):continue
    count['moments']+=1
    if opposite(Q,F,perms,[(0,1),range(2,8)]):count['opposite']+=1
    else:count['survivor']+=1
 print('one6',S,'perms',len(perms),dict(count));assert not count['survivor']
# Two4 with no pair. Cross normalization as in n12.
S=[];F={}
for a,b in product(range(3),repeat=2):
 if a==b:continue
 for s in range(4):
  x=sum((1<<i) for i in range(4) if H[i,a+1]*(-1 if s&1 else 1)<0)+sum((1<<(4+i)) for i in range(4) if H[i,b+1]*(-1 if s&2 else 1)<0)
  S.append(x);F[x]=1 if (b-a)%3==1 else -1
F2=kernel_sign(S,8);assert len(set(F[x]*F2[x] for x in F))==1
Z=np.array([vec(x,8) for x in S]);pall=[]
for p in permutations(range(4)):
 for q in permutations(range(4)):
  for sw in range(2):
   R=tuple([i+4*sw for i in p]+[i+4*(1-sw) for i in q]);
   if all(pword(x,R) in F for x in F):pall.append(R)
assert len(pall)==192
I=[]
for mask in range(64):
 Q=qmat(4,mask);X=H@Q@H
 if X[1,1]==X[2,2]==X[3,3]:I.append(Q)
assert len(I)==10
reps=list(map(int,(Path(__file__).parent/'cross_reps.txt').read_text().split()));C=Counter()
for r in reps:
 B=vec(r,16).reshape(4,4)
 for A,D in product(I,repeat=2):
  Q=np.block([[A,B],[B.T,D]]);C['cases']+=1
  if not moments_ok(Q,Z):continue
  C['moments']+=1
  if opposite(Q,F,pall,[range(4),range(4,8)]):C['opposite']+=1
  else:C['survivor']+=1
print('two4',dict(C));assert not C['survivor']
