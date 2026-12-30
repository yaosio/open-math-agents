from itertools import product,combinations
from collections import Counter
V=list(product(range(3),repeat=4));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=3) for x in V];B=[sum(1<<j for j,y in enumerate(V) if D(x,y)>=2) for x in V]
F=(1<<81)-1;S=sum(1<<i for i in [0,13,32,51,71,73])
def bits(s):
 while s:b=s&-s;s-=b;yield b.bit_length()-1
def en(P,k,S=0):
 if not k:yield S;return
 while P.bit_count()>=k:
  b=P&-P;P^=b;i=b.bit_length()-1;yield from en(P&A[i],k-1,S|b)
def adj(s):
 m=F
 for i in bits(s):m&=B[i]
 return m
N=[{(i-1)%6,(i+1)%6} for i in range(6)]
t=(4,6,4,6,6,6);r=4;nodes=0
def dfs(X,pools):
 global nodes;nodes+=1
 if len(X)==6:return True
 Z=[]
 for i in range(6):
  if i in X:continue
  if pools[i].bit_count()<t[i]:return False
  if not any(j in X for j in N[i]):continue
  v=list(en(pools[i],t[i]))
  if not v:return False
  Z.append((len(v),-t[i],i,v))
 _,_,i,v=min(Z)
 return any(dfs(X|{i:s},[m&~s&(adj(s) if j in N[i] else F) for j,m in enumerate(pools)]) for s in v)
assert not dfs({r:S},[F&~S&(adj(S) if j in N[r] else F) for j in range(6)]);assert nodes==761
print('forbidden 4,6,4,6,6,6',nodes)
W=[
[[7,20,36,49,57],[0,13,32,51,71,73],[11,25,39,60,77],[8,21,43,47,58,63],[10,33,41,56,79],[5,15,28,53,67,72]],
[[1,14,33,49,80],[15,20,37,61,75],[3,25,44,45,56,67],[11,28,39,60,77],[0,13,32,51,71,73],[8,21,43,47,58,63]],
[[3,35,49,70,72],[7,23,37,56,66],[15,19,27,41,80],[8,21,43,47,58,63],[0,13,32,51,71,73],[11,25,28,39,60,77]],
[[7,11,39,77],[0,13,32,51,71,73],[8,21,43,47,58,63],[1,14,33,79],[16,20,31,36,62,75],[5,24,44,46,54,67]],
[[4,35,72],[6,20,36,49,59,70],[1,14,30,78],[8,21,43,47,58,63],[0,13,32,51,71,73],[11,25,28,39,60,77]]]
shapes=[]
for c in W:
 assert len(set(sum(c,[])))==sum(map(len,c))
 assert all(D(V[i],V[j])>=3 for x in c for i,j in combinations(x,2))
 assert all(D(V[a],V[b])>=2 for i in range(6) for a in c[i] for b in c[(i+1)%6])
 shapes.append(tuple(map(len,c)));print('witness',shapes[-1])
G=[tuple((s*i+a)%6 for i in range(6)) for s in (-1,1) for a in range(6)]
M={tuple(t[i] for i in g) for t in shapes for g in G}
def valid(t):
 gaps=[i for i,x in enumerate(t) if x!=6]
 if len(gaps)>=3:return True
 if len(gaps)!=2:return False
 a,b=gaps;d=min(b-a,6-b+a)
 return d>=2 and max(t[a],t[b])<=4 and (d==3 or min(t[a],t[b])<=3)
H=Counter();seen=set()
for t in product(range(7),repeat=6):
 dom=any(all(a<=b for a,b in zip(t,u)) for u in M)
 assert dom==valid(t)
 z=min(tuple(t[i] for i in g) for g in G)
 if z in seen:continue
 seen.add(z);H[sum(t),valid(t)]+=1
for s in range(22,37):print(s,H[s,True]+H[s,False],H[s,False])
