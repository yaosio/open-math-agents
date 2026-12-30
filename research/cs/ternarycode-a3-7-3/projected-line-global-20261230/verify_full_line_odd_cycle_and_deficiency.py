from itertools import product,combinations
from collections import Counter
U={0,3,6,30,45,57,81,111,120,126,129,132,162,171,180,192,207,234}
L=[(0,81,162),(162,171,180),(180,207,234),(45,126,207),(126,129,132),(111,120,129),(30,111,192),(3,30,57),(0,3,6)]
P=list(product(range(3),repeat=5));ix={p:i for i,p in enumerate(P)};d=lambda a,b:sum(x!=y for x,y in zip(a,b))
assert set.union(*map(set,L))==U
assert all(all(d(P[a],P[b])==1 for a,b in combinations(q,2)) for q in L)
assert all(bool(set(L[i])&set(L[j]))==((i-j)%9 in (1,8)) for i,j in combinations(range(9),2))
G=[sum(d(P[x],P[y])==1 for y in U) for x in range(243)]
assert Counter(G[x] for x in U)=={2:9,4:9} and max(G[x] for x in range(243) if x not in U)==3
allL=[];squares=[]
for w in P:
 for i in range(5):
  if w[i]==0:
   q=[ix[w[:i]+(a,)+w[i+1:]] for a in range(3)]
   if set(q)<=U:allL.append(tuple(q))
 for i,j in combinations(range(5),2):
  for a in range(w[i]):
   for b in range(w[j]):
    q=[ix[tuple(a if r==i and s else b if r==j and t else x for r,x in enumerate(w))] for s,t in product(range(2),repeat=2)]
    if set(q)<=U:squares.append(q)
assert set(allL)==set(L) and not squares
Q=list(product(range(3),repeat=2));E=[(i,j) for i,j in combinations(range(9),2) if d(Q[i],Q[j])==1]
b=[min(sum((m>>i&1)!=(m>>j&1) for i,j in E) for m in range(512) if m.bit_count()==s) for s in range(10)]
assert b==[0,4,6,6,8,8,6,6,4,0]
print('PASS: C9 full-line obstruction, degrees, no squares, target boundary',b)
