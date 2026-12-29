"""Independent ordered-pair orbit BFS under coordinate swaps and zero-sum translation generators."""
from itertools import product,combinations
from collections import deque
W=[w for w in product(range(3),repeat=6) if sum(w)%3==0];ix={w:i for i,w in enumerate(W)};N=len(W);L=[tuple(sorted(ix[tuple(map(int,x))] for x in l.split())) for l in open('/tmp/a373-twozero33.txt')];A=L[0];G=[]
for i in range(5):
 p=list(range(6));p[i],p[i+1]=p[i+1],p[i];G.append([ix[tuple(w[j] for j in p)] for w in W])
for i in range(5):
 t=[0]*6;t[i]=1;t[5]=2;G.append([ix[tuple((a+b)%3 for a,b in zip(w,t))] for w in W])
S={A};Q=deque([A])
while Q:
 x=Q.popleft()
 for g in G:
  y=tuple(sorted(g[i] for i in x))
  if y not in S:S.add(y);Q.append(y)
assert len(S)==486
C=sorted(S);ixc={x:i for i,x in enumerate(C)};masks=[sum(1<<i for i in x) for x in C];perm=[[ixc[tuple(sorted(g[j] for j in x))] for x in C] for g in G]
P={(i,j) for i,x in enumerate(masks) for j,y in enumerate(masks) if not x&y};assert len(P)==486*150
R={(ixc[A],ixc[b]) for b in L[1:]};counts=[]
while P:
 x=P.pop();Q=deque([x]);orb={x}
 while Q:
  a,b=Q.popleft()
  for g in perm:
   y=(g[a],g[b]);
   if y not in orb:orb.add(y);Q.append(y)
 P-=orb;assert len(R&orb)==1;counts.append(len(orb))
print('ordered-pair orbits complete',sorted(counts),'normalized sizes',sorted(x//486 for x in counts))
