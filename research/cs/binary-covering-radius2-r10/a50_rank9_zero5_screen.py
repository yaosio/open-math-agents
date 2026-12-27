from collections import deque
from itertools import combinations
def pc(x):return x.bit_count()
for dist in range(6):
 extra=(0,(1<<dist)-1);bad={x^y for x in extra for y in [0,1,2,4,8,16]};good=set(range(32))-bad
 edges=[(y,y^(1<<i))for i in range(5)for y in range(32)if not y>>i&1 and (y in good or y^(1<<i) in good)]
 E={tuple(sorted(e)):j for j,e in enumerate(edges)};P=list(range(len(edges)))
 def root(a):
  while a!=P[a]:P[a]=P[P[a]];a=P[a]
  return a
 def join(a,b):P[root(a)]=root(b)
 for i,j in combinations(range(5),2):
  for y in range(32):
   if y>>i&1 or y>>j&1:continue
   x=y^(1<<i);z=y^(1<<j);w=x^(1<<j)
   if len({y,x,z,w}&good)>=3:
    join(E[tuple(sorted([y,x]))],E[tuple(sorted([z,w]))])
    join(E[tuple(sorted([y,z]))],E[tuple(sorted([x,w]))])
 G=[[]for _ in range(32)]
 for i,(y,z) in enumerate(edges):
  G[y].append((z,1<<root(i)));G[z].append((y,1<<root(i)))
 comp=[-1]*32;sig=[0]*32;H=[]
 for y in range(32):
  if comp[y]>=0:continue
  c=len(H);Q=[y];comp[y]=c
  for u in Q:
   for v,s in G[u]:
    if comp[v]<0:comp[v]=c;sig[v]=sig[u]^s;Q.append(v)
  H.append(len(Q))
 # Signature equality is sufficient; cycles may impose further identifications but ignoring them is safe.
 B=[]
 for d in range(1,32):
  if pc(d)<3:continue
  S=set();unk=0
  for y in range(32):
   z=y^d
   if z<y:continue
   if comp[y]==comp[z]:S.add(sig[y]^sig[z])
   else:unk+=1
  n=len(S)+unk+2+(extra[0]^extra[1]==d and extra[0]!=extra[1]);B.append((n,d,len(S),unk))
 print(dist,'good',len(good),'components',H,'classes',len(set(root(i)for i in range(len(edges)))),'best',min(B))
