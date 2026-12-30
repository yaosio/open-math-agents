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
P3=list(product(range(3),repeat=3))
reps=[[(0,0,2),(0,1,1),(0,2,0),(1,0,0)],[(0,0,0),(0,1,1),(1,0,1),(1,1,0)],[(0,0,2),(0,1,1),(1,0,1),(1,1,0)],[(0,0,2),(0,2,0),(1,0,1),(1,1,0)]]
def comp(n,k):
 if not k:
  if not n:yield ()
  return
 for i in range(min(n,6)+1):
  for t in comp(n-i,k-1):yield(i,)+t
last=[]
for idx,h in enumerate(reps):
 U=[p for p in P3 if all(D(p,q)>=2 for q in h)];O=[p for p in P3 if p not in h and p not in U];J=[[j for j,q in enumerate(h) if D(p,q)==1] for p in O];N=[[j for j,q in enumerate(U) if D(p,q)==1] for p in U]
 paths={frozenset((i,j,k,l)) for i in range(len(U)) for j in N[i] for k in N[j] if k!=i for l in N[k] if l not in (i,j) and D(U[i],U[l])<=2}
 cnt=[0]*4
 for e in product(range(3),repeat=4):
  slack=28+sum(e)+sum(2-max(e[j] for j in t) for t in J)+6*len(U)-100
  for d in range(max(0,slack+1)):
   for df in comp(d,len(U)):
    cnt[0]+=1;t=[6-x for x in df];n6=[sum(t[j]==6 for j in N[i]) for i in range(len(U))];n5=[sum(t[j]>=5 for j in N[i]) for i in range(len(U))]
    if any(t[i]>=4 and t[i]+n6[i]>8 for i in range(len(U))):continue
    cnt[1]+=1
    if any((t[i]>=6 and n6[i]>=2 and n5[i]>=4) or (t[i]>=5 and n6[i]>=3 and n5[i]>=4) for i in range(len(U))):continue
    cnt[2]+=1
    if any(all(t[i]==6 for i in q) for q in paths):continue
    cnt[3]+=1
    if idx==3:assert not any(e);last.append(tuple(t))
 assert cnt==[[3039,2299,2299,2139],[36,0,0,0],[36,3,0,0],[36,19,19,18]][idx]
 print('orbit',idx,cnt)
assert U==[(0,1,1),(1,2,2),(2,0,0),(2,1,1),(2,1,2),(2,2,1),(2,2,2)] and len(last)==18
def avail(p,X):
 R=FULL
 for i,s in X.items():
  d=D(p,U[i])
  if d==1:R&=pool(s)
  elif d==2:R&=~s
 return R
T=Counter()
for t in last:
 root=next(i for i in (3,4,5,6) if t[i]==6);assert any(t[j]>=5 and D(U[root],U[j])==1 for j in range(7));X={root:S}
 def dfs():
  if len(X)==6:
   if next(enum(avail(U[2],X),t[2]),None) is None:return
   T['connected']+=1
   caps=[2 if next(enum(avail(p,X),2),None) is not None else int(bool(avail(p,X))) for p in O]
   if sum(t)+28+sum(caps)>=100:T['surv']+=1
   return
  opts=[]
  for i in range(7):
   if i==2 or i in X or not any(D(U[i],U[j])==1 for j in X):continue
   R=avail(U[i],X);opts.append((R.bit_count(),i,R))
  assert opts
  _,i,R=min(opts)
  for z in enum(R,t[i]):X[i]=z;dfs();del X[i]
 dfs()
assert T=={'connected':96}
print('last U7 connected assignments',T,'zero survivors')
