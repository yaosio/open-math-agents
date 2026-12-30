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

H=[(0,0,0),(0,1,1),(0,2,2)]
import sys
d=int(sys.argv[1])
U,O,N,R=profile_data(H,d)
G=[]
for pi in permutations(range(3)):
 for pp in product(list(permutations(range(3))),repeat=3):
  def g(w):return tuple(pp[i][w[pi[i]]] for i in range(3))
  if {g(w) for w in H}==set(H):G.append([U.index(g(w)) for w in U])
assert len(G)==24
C=sorted(set(min(tuple(t[j] for j in p) for p in G) for t in R))
print("profiles",d,len(R),len(C))
for t in C:print("profile",*t)
