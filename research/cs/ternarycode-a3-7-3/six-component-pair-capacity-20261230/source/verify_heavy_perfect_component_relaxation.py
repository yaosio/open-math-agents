from itertools import product,combinations
from functools import lru_cache
from collections import Counter
P=list(product(range(3),repeat=3));dist=lambda a,b:sum(x!=y for x,y in zip(a,b));H=[(0,i,i) for i in range(3)];U=[x for x in P if min(dist(x,y) for y in H)>=2];O=[x for x in P if x not in U+H];N=[sum(1<<j for j,y in enumerate(U) if dist(x,y)==1) for x in U];V=list(product(range(3),repeat=4));F=(1<<81)-1;ix={x:i for i,x in enumerate(V)}
A=[sum(1<<j for j,y in enumerate(V) if dist(x,y)>=3) for x in V];B=[sum(1<<j for j,y in enumerate(V) if dist(x,y)>=2) for x in V]
def bits(s):
 while s:b=s&-s;s-=b;yield b.bit_length()-1
def en(m,k,s=0):
 if not k:yield s;return
 while m.bit_count()>=k:
  b=m&-m;m-=b;i=b.bit_length()-1;yield from en(m&A[i],k-1,s|b)
def adj(s):
 m=F
 for i in bits(s):m&=B[i]
 return m
T=[sum(1<<i for i in s) for s in [[0,13,32,51,71,73],[8,21,43,47,58,63],[11,25,28,39,60,77]]];J=[adj(s) for s in T]
@lru_cache(None)
def cap2(m):return any(m&A[i] for i in bits(m))
R=set()
for s in en(A[0],8,1):
 for v in V:R.add(sum(1<<ix[tuple((a+b)%3 for a,b in zip(V[i],v))] for i in bits(s)))
assert len(R)==72
assert Counter(tuple(sorted((p&t).bit_count() for t in T)) for p in R)=={(0,0,0):24,(0,0,3):24,(1,1,1):24}
HH=[]
for r in sorted(R):
 for a,b in combinations(bits(r),2):
  s=r^1<<a^1<<b;HH.append((s,adj(s)))
assert len(set(s for s,t in HH))==2592
@lru_cache(None)
def cand(f,ps,ds):
 R=[]
 for a,b in HH:
  if a&f:continue
  v=tuple(p&(b if d==1 else ~a if d==2 else F) for p,d in zip(ps,ds))
  if all(map(cap2,v)):R.append((a,v))
 return tuple(R)
hist=Counter();nodes=0
for m in range(1,4096):
 if m.bit_count()<2:continue
 q=m&-m;b=0
 while q:
  b|=q;r=0
  for i in bits(q):r|=N[i]
  q=r&m&~b
 if b!=m:continue
 v=list(bits(m));cols=[]
 def rec(i,c):
  if i==len(v):cols.append(c);return
  for k in range(3 if i else 1):
   if all(c[j]!=k or dist(U[v[i]],U[v[j]])==3 for j in range(i)):rec(i+1,c+[k])
 rec(0,[])
 for c in cols:
  ps=[]
  for p in O:
   pool=F
   for j,k in zip(v,c):
    d=dist(p,U[j])
    if d==1:pool&=J[k]
    elif d==2:pool&=~T[k]
   ps.append(pool)
  ps=tuple(ps);VV=[]
  for h in H:
   f=0
   for j,k in zip(v,c):
    if dist(h,U[j])<=2:f|=T[k]
   VV.append(cand(f,ps,tuple(dist(h,p) for p in O)))
  VV.sort(key=len)
  def dfs(i,used,ps):
   global nodes;nodes+=1
   if i==3:return True
   for s,v in VV[i]:
    if s&used:continue
    q=tuple(a&b for a,b in zip(v,ps))
    if all(map(cap2,q)) and dfs(i+1,used|s,q):return True
   return False
  assert dfs(0,0,ps);hist[m.bit_count()]+=1
assert hist=={2:36,3:72,4:72,5:72,6:72};assert nodes==1298
print(hist,nodes)
