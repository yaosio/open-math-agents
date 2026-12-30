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
def comp(n,k):
 if not k:
  if not n:yield ()
  return
 for a in range(min(n,6)+1):
  for t in comp(n-a,k-1):yield (a,)+t
H=[(0,0,0),(0,1,1),(1,0,2)];P3=list(product(range(3),repeat=3));U=[p for p in P3 if all(D(p,q)>=2 for q in H)];O=[p for p in P3 if p not in U+H];N=[[j for j,q in enumerate(U) if D(p,q)==1] for p in U];J=[[j for j,q in enumerate(H) if D(p,q)==1] for p in O]
assert len(U)==10 and len(O)==14
def csets(t):
 todo=set(i for i in range(len(U)) if t[i]==6);C=[]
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
def valid(t):
 n6=[sum(t[j]==6 for j in N[i]) for i in range(10)];n5=[sum(t[j]>=5 for j in N[i]) for i in range(10)]
 if any(t[i]>=4 and t[i]+n6[i]>8 for i in range(10)):return False
 if any(t[i]>=6 and n6[i]>=2 and n5[i]>=4 or t[i]>=5 and n6[i]>=3 and n5[i]>=4 for i in range(10)):return False
 C=csets(t)
 if not feasible(C):return False
 if any(t[i]==5 and any(len(set(c)&set(N[i]))>=3 for c in C) for i in range(10)):return False
 return True
slacks={e:21+sum(e)+sum(2-max(e[j] for j in l) for l in J)+60-100 for e in product(range(3),repeat=3)}
assert {e:s for e,s in slacks.items() if s>=0}=={(0,0,0):9,(0,0,1):4,(0,1,0):4,(1,0,0):4,(1,0,1):1,(1,1,0):1}
for e in ((1,0,1),(1,1,0)):
 assert not any(valid(tuple(6-x for x in df)) for d in range(slacks[e]+1) for df in comp(d,10))
high=[tuple(6-x for x in df) for d in range(5) for df in comp(d,10) if valid(tuple(6-x for x in df))]
assert Counter(sum(t) for t in high)=={56:35,57:1}
from functools import lru_cache
@lru_cache(maxsize=30000)
def clist(P,k):return tuple(enum(P,k))
counts=Counter()
for t in high:
 roots=[i for i in range(10) if t[i]==6 and any(t[j]>=5 for j in N[i])];assert roots
 root=max(roots,key=lambda i:(sum(t[j] for j in N[i]),len(N[i])));X={root:S}
 def avail(p):
  R=FULL
  for i,s in X.items():
   d=D(p,U[i])
   if d==1:R&=pool(s)
   elif d==2:R&=~s
  return R
 def dfs():
  counts[sum(t),'nodes']+=1
  if len(X)==10:raise RuntimeError('unexpected local completion')
  opts=[]
  for i in range(10):
   if i in X:continue
   R=avail(U[i])
   if R.bit_count()<t[i]:return
   if not any(j in X for j in N[i]):continue
   z=clist(R,t[i])
   if not z:return
   opts.append((len(z),-t[i],i,z))
  _,__,i,z=min(opts)
  for q in z:X[i]=q;dfs();del X[i]
 dfs();counts[sum(t),'profiles']+=1
assert counts=={(56,'nodes'):835,(56,'profiles'):35,(57,'nodes'):7,(57,'profiles'):1}
print('H3 U10 excess>0 and mass>=56 all excluded',counts)
@lru_cache(maxsize=100000)
def has2(P):return any(P&A[i] for i in bits(P))
pool=lru_cache(maxsize=60000)(pool)
G=[]
for pi in permutations(range(3)):
 for pp in product(list(permutations(range(3))),repeat=3):
  def g(w):return tuple(pp[i][w[pi[i]]] for i in range(3))
  if {g(w) for w in H}==set(H):G.append([U.index(g(w)) for w in U])
assert len(G)==2
I={v:i for i,v in enumerate(V)};Q=set()
for T in enum(A[0],8,1):
 for v in V:Q.add(sum(1<<I[tuple((a+b)%3 for a,b in zip(V[i],v))] for i in bits(T)))
assert len(Q)==72
@lru_cache(maxsize=100000)
def heavyok(P):return any((P&q).bit_count()>=7 for q in Q)
Pfx=U+H+O;rel=[[D(p,q) for q in Pfx] for p in Pfx]
GS=[]
for pi in permutations(range(4)):
 for pp in product(list(permutations(range(3))),repeat=4):
  g=[1<<I[tuple(pp[i][v[pi[i]]] for i in range(4))] for v in V]
  if sum(g[i] for i in bits(S))==S:GS.append(g)
assert len(GS)==24
def leader(s):return all(sum(g[i] for i in bits(s))>=s for g in GS)
for mass in (53,):
 profiles=[tuple(6-x for x in df) for df in comp(60-mass,10) if valid(tuple(6-x for x in df))]
 R=sorted(set(min(tuple(t[j] for j in p) for p in G) for t in profiles))
 assert (len(profiles),len(R))==({53:(3645,1847)}[mass])
 total=Counter()
 for t in R:
  roots=[i for i in range(10) if t[i]==6 and any(t[j]>=5 for j in N[i])];assert roots
  root=max(roots,key=lambda i:(sum(t[j] for j in N[i]),len(N[i])))
  def update(dom,i,s):
   q=dom.copy();p=pool(s);q[i]=s
   for j,d in enumerate(rel[i]):
    if d==1:q[j]&=p
    elif d==2:q[j]&=~s
   return q
  def dfs(mask,dom):
   total['nodes']+=1;deficit=0
   for p in dom[13:]:
    if not has2(p):
     deficit+=1 if p else 2
     if deficit>mass-51:total['covered']+=1;return
   if mask!=1023:
    opts=[]
    for i in range(10):
     if mask>>i&1:continue
     p=dom[i]
     if p.bit_count()<t[i]:total['small']+=1;return
     if any(mask>>j&1 for j in N[i]):
      z=clist(p,t[i])
      if not z:total['empty']+=1;return
      opts.append((len(z),-t[i],i,z))
    _,__,i,z=min(opts)
   if any(not heavyok(p) for p in dom[10:13]):total['heavy']+=1;return
   if mask==1023:raise RuntimeError('unexpected local completion')
   for q in z:
    if mask.bit_count()==1 and not leader(q):continue
    dfs(mask|1<<i,update(dom,i,q))
  dfs(1<<root,update([FULL]*len(Pfx),root,S));total['profiles']+=1
 expected={53:{'nodes':130934,'empty':71935,'small':14331,'covered':8095,'profiles':1847}}
 assert total==expected[mass]
 print('H3 U10 mass excluded',mass,total)
