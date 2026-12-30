from itertools import product,combinations,permutations
from collections import Counter
V=list(product(range(3),repeat=4));D=lambda a,b:sum(x!=y for x,y in zip(a,b));FULL=(1<<81)-1
A=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=3) for x in V];B=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=2) for x in V]
def bits(S):
 while S:
  z=S&-S;S^=z;yield z.bit_length()-1
def enum(P,k,S=0):
 if k==0:yield S;return
 while P.bit_count()>=k:
  q=P&-P;P^=q;i=q.bit_length()-1;yield from enum(P&A[i],k-1,S|q)
def pool(S):
 R=FULL
 for i in bits(S):R&=B[i]
 return R
def maxcl(N):
 adj=[sum(1<<j for j,y in enumerate(N) if not x&y and i!=j) for i,x in enumerate(N)]
 def can(P,k):
  if k==0:return True
  while P.bit_count()>=k:
   b=P&-P;P^=b;i=b.bit_length()-1
   if can(P&adj[i],k-1):return True
  return False
 return next(k for k in range(min(7,len(N)),-1,-1) if can((1<<len(N))-1,k))
H=Counter()
for S in enum(A[0],3,1):
 N=list(enum(pool(S),6));H[len(N),maxcl(N)]+=1
assert H=={(16,4):768,(28,4):768,(0,0):448,(33,3):192}
print('center4',H)
H=Counter();R=Counter()
for S in enum(A[0],4,1):
 P=pool(S);N=list(enum(P,6));H[len(N)]+=1
 if N:
  assert len(N)==3 and all(not a&b for a,b in combinations(N,2))
  Q=P&~(N[0]|N[1]|N[2]);m=next(k for k in range(6,-1,-1) if next(enum(Q,k),None) is not None);R[m]+=1
assert H=={0:1840,3:480} and R=={4:480}
print('center5',H,R)
H=Counter();valid=set()
for S in enum(A[0],5,1):
 P=pool(S);N=list(enum(P,6));H[len(N)]+=1
 if next(enum(P,5),None) is not None:valid.add(S)
assert H=={0:832,2:96}
S=sum(1<<i for i in [0,13,32,51,71,73]);I={p:i for i,p in enumerate(V)};W=[V[i] for i in bits(S)]
orb={sum(1<<I[tuple((s*(w[j]-o[j]))%3 for s,j in zip(sign,pi))] for w in W) for o in W for pi in permutations(range(4)) for sign in product((1,2),repeat=4)}
assert orb==valid and len(orb)==96
P=pool(S);N=list(enum(P,6));assert len(N)==2 and not N[0]&N[1] and not N[1]&~pool(N[0]);assert set(enum(pool(N[0]),6))=={S,N[1]} and set(enum(pool(N[1]),6))=={S,N[0]}
R=P&~(N[0]|N[1]);Q=list(enum(R,5));assert len(Q)==6 and all(a&b for a,b in combinations(Q,2))
print('center6',H,'compatible size5 orbit',len(orb),'three-set component',[list(bits(z)) for z in [S,*N]])
print('star facts verified')
H5=Counter()
for T in enum(A[0],4,1):
 Q=list(enum(pool(T),6))
 if Q:H5[sum(not b&~pool(a) for a,b in combinations(Q,2))]+=1
assert H5=={1:480}
H=[(0,0,2),(0,1,1),(0,2,0),(1,0,0)]
U=[p for p in product(range(3),repeat=3) if all(D(p,q)>=2 for q in H)]
O=[p for p in product(range(3),repeat=3) if p not in H+U]
N=[[j for j,q in enumerate(U) if D(p,q)==1] for p in U]
J=[[j for j,q in enumerate(H) if D(p,q)==1] for p in O]
def comp(n,k):
 if not k:
  if not n:yield()
  return
 for i in range(min(n,6)+1):
  for t in comp(n-i,k-1):yield(i,)+t
def csets(t):
 todo=set(i for i in range(8) if t[i]==6);C=[]
 while todo:
  v=todo.pop();c=[v]
  for i in c:
   for j in N[i]:
    if j in todo:todo.remove(j);c.append(j)
  C.append(c)
 return C
def feasible(C):
 for c in C:
  colors={}
  def dfs(k):
   if k==len(c):return True
   i=c[k];F={colors[j] for j in colors if D(U[i],U[j])<=2}
   for z in range(3):
    if z in F:continue
    colors[i]=z
    if dfs(k+1):return True
    del colors[i]
   return False
  if not dfs(0):return False
 return True
counts=Counter();high=[];all_profiles=[]
for e in product(range(3),repeat=4):
 slack=28+sum(e)+sum(2-max(e[j] for j in t) for t in J)+6*len(U)-100
 for d in range(max(0,slack+1)):
  for df in comp(d,len(U)):
   t=[6-x for x in df];n6=[sum(t[j]==6 for j in N[i]) for i in range(8)]
   if any(t[i]>=4 and t[i]+n6[i]>8 for i in range(8)):continue
   C=csets(t)
   if not feasible(C):continue
   assert not any(e)
   counts['before']+=1
   if any(t[i]==5 and any(len(set(c)&set(N[i]))>=3 for c in C) for i in range(8)):continue
   counts['after']+=1
   all_profiles.append(tuple(t))
   if sum(t)>=44:high.append(t)
assert counts=={'before':2129,'after':2099}
assert Counter(sum(t) for t in high)=={44:188,45:49,46:7}
print('component rule',counts,'high profiles',Counter(sum(t) for t in high))
def avail(p,X):
 R=FULL
 for i,s in X.items():
  d=D(p,U[i])
  if d==1:R&=pool(s)
  elif d==2:R&=~s
 return R
counts=Counter()
for t in high:
 roots=[i for i in range(8) if t[i]==6 and any(t[j]>=5 for j in N[i])];assert roots
 X={roots[0]:S}
 def dfs():
  counts[sum(t),'nodes']+=1
  if len(X)==8:
   counts[sum(t),'local']+=1
   return
  opts=[]
  for i in range(8):
   if i in X or not any(D(U[i],U[j])==1 for j in X):continue
   R=avail(U[i],X);opts.append((R.bit_count(),-t[i],i,R))
  assert opts
  _,__,i,R=min(opts)
  for z in enum(R,t[i]):
   X[i]=z;dfs();del X[i]
 dfs();counts[sum(t),'profiles']+=1
assert counts=={(46,'profiles'):7,(46,'nodes'):83,(45,'profiles'):49,(45,'nodes'):6107,(44,'profiles'):188,(44,'nodes'):136818}
print('all high uncovered mass profiles excluded',counts)
from functools import lru_cache
profiles=[]
for df in comp(5,8):
 t=tuple(6-x for x in df);n6=[sum(t[j]==6 for j in N[i]) for i in range(8)]
 if any(t[i]>=4 and t[i]+n6[i]>8 for i in range(8)):continue
 C=csets(t)
 if not feasible(C):continue
 if any(t[i]==5 and any(len(set(c)&set(N[i]))>=3 for c in C) for i in range(8)):continue
 profiles.append(t)
assert len(profiles)==542
G=[]
for pi in permutations(range(3)):
 for pp in product(list(permutations(range(3))),repeat=3):
  def g(w):return tuple(pp[i][w[pi[i]]] for i in range(3))
  if {g(w) for w in H}==set(H):G.append([U.index(g(w)) for w in U])
R=sorted(set(min(tuple(t[j] for j in p) for p in G) for t in profiles))
assert len(G)==2 and len(R)==283 and set(R)<=set(profiles)
I={v:i for i,v in enumerate(V)};Q=set()
for T in enum(A[0],8,1):
 for v in V:Q.add(sum(1<<I[tuple((a+b)%3 for a,b in zip(V[i],v))] for i in bits(T)))
assert len(Q)==72
pool=lru_cache(maxsize=60000)(pool)
@lru_cache(maxsize=100000)
def has2(P):return any(P&A[i] for i in bits(P))
@lru_cache(maxsize=30000)
def clist(P,k):return tuple(enum(P,k))
@lru_cache(maxsize=100000)
def heavyok(P):return any((P&q).bit_count()>=7 for q in Q)
Pfx=U+H+O;rel=[[D(p,q) for q in Pfx] for p in Pfx]
total=Counter()
for t in R:
 roots=[i for i in range(8) if t[i]==6 and any(t[j]>=5 for j in N[i])];assert roots
 root=max(roots,key=lambda i:(sum(t[j] for j in N[i]),len(N[i])))
 def update(dom,i,s):
  q=dom.copy();p=pool(s);q[i]=s
  for j,d in enumerate(rel[i]):
   if d==1:q[j]&=p
   elif d==2:q[j]&=~s
  return q
 def dfs(mask,dom):
  total['nodes']+=1;deficit=0
  for p in dom[12:]:
   if not has2(p):
    deficit+=1 if p else 2
    if deficit>1:total['covered']+=1;return
  if mask!=255:
   opts=[]
   for i in range(8):
    if mask>>i&1:continue
    p=dom[i]
    if p.bit_count()<t[i]:total['small']+=1;return
    if any(mask>>j&1 for j in N[i]):
     z=clist(p,t[i])
     if not z:total['empty']+=1;return
     opts.append((len(z),-t[i],i,z))
   _,__,i,z=min(opts)
  if any(not heavyok(p) for p in dom[8:12]):total['heavy']+=1;return
  if mask==255:total['local']+=1;return
  for q in z:dfs(mask|1<<i,update(dom,i,q))
 dfs(1<<root,update([FULL]*len(Pfx),root,S));total['profiles']+=1
assert total=={'nodes':123063,'empty':54408,'covered':30122,'small':7166,'profiles':283}
print('mass43 excluded',total)
