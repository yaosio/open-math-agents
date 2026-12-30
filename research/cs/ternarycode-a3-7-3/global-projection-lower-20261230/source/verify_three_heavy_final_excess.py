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
from functools import lru_cache
def comp(n,k):
 if not k:
  if not n:yield ()
  return
 for a in range(min(n,6)+1):
  for t in comp(n-a,k-1):yield (a,)+t
@lru_cache(maxsize=30000)
def clist(P,k):return tuple(enum(P,k))
pool=lru_cache(maxsize=60000)(pool)
def profile_data(H,d):
 P3=list(product(range(3),repeat=3));U=[p for p in P3 if all(D(p,q)>=2 for q in H)];O=[p for p in P3 if p not in H+U];N=[[j for j,q in enumerate(U) if D(p,q)==1] for p in U];l=len(U)
 def csets(m):
  todo=set(i for i in range(l) if m>>i&1);C=[]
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
 Cs=[csets(m) for m in range(1<<l)];good=[feasible(c) for c in Cs];R=[]
 for df in comp(d,l):
  t=tuple(6-x for x in df);n6=[sum(t[j]==6 for j in N[i]) for i in range(l)];n5=[sum(t[j]>=5 for j in N[i]) for i in range(l)]
  if any(t[i]>=4 and t[i]+n6[i]>8 for i in range(l)):continue
  if any(t[i]>=6 and n6[i]>=2 and n5[i]>=4 or t[i]>=5 and n6[i]>=3 and n5[i]>=4 for i in range(l)):continue
  m=sum(1<<i for i,v in enumerate(t) if v==6)
  if not good[m]:continue
  if any(t[i]==5 and any(len(set(c)&set(N[i]))>=3 for c in Cs[m]) for i in range(l)):continue
  R.append(t)
 return U,O,N,R
for H,deficit in [([(0,0,0),(0,1,1),(1,0,1)],5), ([(0,0,0),(0,1,1),(0,2,2)],4)]:
 for d in range(deficit):assert not profile_data(H,d)[3]
 U,O,N,R=profile_data(H,deficit);l=len(U);assert len(R)==6;counts=Counter()
 for t in R:
  roots=[i for i in range(l) if t[i]==6 and any(t[j]>=5 for j in N[i])];assert roots
  root=max(roots,key=lambda i:(sum(t[j] for j in N[i]),len(N[i])));X={root:S}
  def avail(p):
   P=FULL
   for i,s in X.items():
    d=D(p,U[i])
    if d==1:P&=pool(s)
    elif d==2:P&=~s
   return P
  def dfs():
   counts['nodes']+=1
   if len(X)==l:raise RuntimeError('unexpected completion')
   opts=[]
   for i in range(l):
    if i in X:continue
    P=avail(U[i])
    if P.bit_count()<t[i]:return
    if not any(j in X for j in N[i]):continue
    z=clist(P,t[i])
    if not z:return
    opts.append((len(z),-t[i],i,z))
   _,__,i,z=min(opts)
   for q in z:X[i]=q;dfs();del X[i]
  dfs();counts['profiles']+=1
 assert counts=={'nodes':30,'profiles':6}
 print('local deficit excluded',l,deficit,counts)
 # Check all excess cases by capacity before the last U12 test.
 J=[[j for j,q in enumerate(H) if D(p,q)==1] for p in O]
 for e in product(range(3),repeat=3):
  slack=21+sum(e)+sum(2-max(e[j] for j in jset) for jset in J)+6*l-100
  if l==11 and sum(e)>=2:assert slack<=5
  if l==12 and sum(e)>=3 and e!=(1,1,1):assert slack<=4
I={v:i for i,v in enumerate(V)};Q=set()
for T in enum(A[0],8,1):
 for v in V:Q.add(sum(1<<I[tuple((a+b)%3 for a,b in zip(V[i],v))] for i in bits(T)))
assert len(Q)==72
GS=[]
for pi in permutations(range(4)):
 for pp in product(list(permutations(range(3))),repeat=4):
  g=[1<<I[tuple(pp[i][v[pi[i]]] for i in range(4))] for v in V]
  if sum(g[i] for i in bits(S))==S:GS.append(g)
assert len(GS)==24
def leader(s):return all(sum(g[i] for i in bits(s))>=s for g in GS)
H=[(0,0,0),(0,1,1),(0,2,2)];U,O,N,_=profile_data(H,4)
G=[]
for pi in permutations(range(3)):
 for pp in product(list(permutations(range(3))),repeat=3):
  def g(w):return tuple(pp[i][w[pi[i]]] for i in range(3))
  if {g(w) for w in H}==set(H):G.append([U.index(g(w)) for w in U])
assert len(G)==24
@lru_cache(maxsize=100000)
def heavy8ok(P):return any((P&q).bit_count()>=8 for q in Q)
for d in range(5,9):
 U,O,N,R=profile_data(H,d);l=len(U);R=sorted(set(min(tuple(t[j] for j in p) for p in G) for t in R));Pfx=U+H+O;rel=[[D(p,q) for q in Pfx] for p in Pfx];total=Counter()
 assert len(R)=={5:6,6:56,7:226,8:826}[d]
 for t in R:
  roots=[i for i in range(l) if t[i]==6 and any(t[j]>=5 for j in N[i])];assert roots
  root=max(roots,key=lambda i:(sum(t[j] for j in N[i]),len(N[i])))
  def update(dom,i,s):
   q=dom.copy();p=pool(s);q[i]=s
   for j,dd in enumerate(rel[i]):
    if dd==1:q[j]&=p
    elif dd==2:q[j]&=~s
   return q
  def dfs(mask,dom):
   total['nodes']+=1
   if sum(not p for p in dom[l+3:])>8-d:total['covered']+=1;return
   if mask!=(1<<l)-1:
    opts=[]
    for i in range(l):
     if mask>>i&1:continue
     p=dom[i]
     if p.bit_count()<t[i]:total['small']+=1;return
     if any(mask>>j&1 for j in N[i]):
      z=clist(p,t[i])
      if not z:total['empty']+=1;return
      opts.append((len(z),-t[i],i,z))
    _,__,i,z=min(opts)
   if any(not heavy8ok(p) for p in dom[l:l+3]):total['heavy']+=1;return
   if mask==(1<<l)-1:raise RuntimeError('unexpected local completion')
   for q in z:
    if mask.bit_count()==1 and not leader(q):continue
    dfs(mask|1<<i,update(dom,i,q))
  dfs(1<<root,update([FULL]*len(Pfx),root,S));total['profiles']+=1
 assert total=={5:{'nodes':18,'small':6,'profiles':6},6:{'nodes':307,'small':77,'profiles':56,'empty':43},7:{'nodes':1294,'small':262,'empty':242,'profiles':226,'covered':1},8:{'nodes':7780,'empty':2082,'small':1199,'profiles':826,'covered':232}}[d]
 print('U12 e111 excluded',d,total)
@lru_cache(maxsize=100000)
def has2(P):return any(P&A[i] for i in bits(P))
@lru_cache(maxsize=100000)
def heavyok(P,k):return any((P&q).bit_count()>=k for q in Q)
expected={
 (11,(1,0,0),6):(62,308),(11,(1,0,0),7):(421,3237),(11,(1,0,0),8):(1881,22290),
 (12,(2,0,0),5):(17,51),(12,(2,0,0),6):(148,689),(12,(2,0,0),7):(652,3506),
 (12,(1,1,0),5):(17,53),(12,(1,1,0),6):(148,701),(12,(1,1,0),7):(652,3725),(12,(1,1,0),8):(2374,20755),(12,(1,1,0),9):(6915,85027)}
for H,e,min_d in [ ([(0,0,0),(0,1,1),(1,0,1)],(1,0,0),6), ([(0,0,0),(0,1,1),(0,2,2)],(2,0,0),5), ([(0,0,0),(0,1,1),(0,2,2)],(1,1,0),5) ]:
 U,O,N,_=profile_data(H,min_d);l=len(U);J=[[j for j,q in enumerate(H) if D(p,q)==1] for p in O]
 capO=[2-max(e[j] for j in a) for a in J];slack=21+sum(e)+sum(capO)+6*l-100;needH=[7+x for x in e]
 G=[];eh=set()
 for pi in permutations(range(3)):
  for pp in product(list(permutations(range(3))),repeat=3):
   def g(w):return tuple(pp[i][w[pi[i]]] for i in range(3))
   if {g(w) for w in H}==set(H):
    eh.add(tuple(e[H.index(g(w))] for w in H))
    if all(e[H.index(g(w))]==e[i] for i,w in enumerate(H)):G.append([U.index(g(w)) for w in U])
 assert len(G)==(2 if l==11 else 8) and eh==set(permutations(e))
 Pfx=U+H+O;rel=[[D(p,q) for q in Pfx] for p in Pfx]
 for d in range(min_d,slack+1):
  _,_,_,profiles=profile_data(H,d);R=sorted(set(min(tuple(t[j] for j in p) for p in G) for t in profiles));total=Counter()
  for t in R:
   roots=[i for i in range(l) if t[i]==6 and any(t[j]>=5 for j in N[i])];assert roots
   root=max(roots,key=lambda i:(sum(t[j] for j in N[i]),len(N[i])))
   def update(dom,i,s):
    q=dom.copy();p=pool(s);q[i]=s
    for j,dd in enumerate(rel[i]):
     if dd==1:q[j]&=p
     elif dd==2:q[j]&=~s
    return q
   def dfs(mask,dom):
    total['nodes']+=1;deficit=0
    for p,c in zip(dom[l+3:],capO):
     if c==1:deficit+=not p
     elif c==2 and not has2(p):deficit+=1 if p else 2
     if deficit>slack-d:total['covered']+=1;return
    if mask!=(1<<l)-1:
     opts=[]
     for i in range(l):
      if mask>>i&1:continue
      p=dom[i]
      if p.bit_count()<t[i]:total['small']+=1;return
      if any(mask>>j&1 for j in N[i]):
       z=clist(p,t[i])
       if not z:total['empty']+=1;return
       opts.append((len(z),-t[i],i,z))
     _,__,i,z=min(opts)
    if any(not heavyok(p,k) for p,k in zip(dom[l:l+3],needH)):total['heavy']+=1;return
    if mask==(1<<l)-1:raise RuntimeError('unexpected local completion')
    for q in z:
     if mask.bit_count()==1 and not leader(q):continue
     dfs(mask|1<<i,update(dom,i,q))
   dfs(1<<root,update([FULL]*len(Pfx),root,S));total['profiles']+=1
  assert (total['profiles'],total['nodes'])==expected[l,e,d]
  print('exact e excluded',l,e,d,total)
