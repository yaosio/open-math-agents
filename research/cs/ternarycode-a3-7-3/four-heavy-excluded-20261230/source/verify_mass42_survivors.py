"""Independent pair-domain check of the 48 remaining mass42 uncovered assignments.
Only covered domains needed if their exact compatibility system is inconsistent.
"""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
P=list(product(range(3),repeat=3));V=list(product(range(3),repeat=4))
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
H=[(0,0,2),(0,1,1),(0,2,0),(1,0,0)]
U=[p for p in P if all(D(p,q)>=2 for q in H)]
O=[p for p in P if p not in H+U]
def compat(a,b,d):return d>=3 or all(D(V[i],V[j])>=3-d for i in a for j in b)
pairs=[(i,j) for i,j in combinations(range(81),2) if D(V[i],V[j])>=3]
def check(dom):
 for i,x in enumerate(dom):
  if not x:return False
 if all(len(x)==1 for x in dom):return all(compat(dom[i][0],dom[j][0],D(O[i],O[j])) for i,j in combinations(range(len(O)),2))
 # Full exact arc consistency followed by branch on smallest domain.
 while True:
  changed=False
  for i,j in product(range(len(O)),repeat=2):
   if i==j or (d:=D(O[i],O[j]))==3:continue
   x=[a for a in dom[i] if any(compat(a,b,d) for b in dom[j])]
   if not x:return False
   if len(x)<len(dom[i]):changed=True;dom[i]=x
  if not changed:break
 if all(len(x)==1 for x in dom):return True
 i=min((i for i,x in enumerate(dom) if len(x)>1),key=lambda i:len(dom[i]))
 for a in dom[i]:
  q=dom.copy();q[i]=[a]
  if check(q):return True
 return False
data=Path('../scratch-cache/four-heavy-mass42-survivors.txt').read_text().splitlines()
assert len(data)==48
stats=Counter()
for line in data:
 X=[tuple(map(int,w.rstrip(',').split(','))) for w in line.split()]
 assert len(X)==8 and sum(map(len,X))==42 and all(len(x)==len(set(x)) for x in X)
 assert all(D(V[i],V[j])>=3 for x in X for i,j in combinations(x,2))
 assert all(compat(a,b,D(U[i],U[j])) for i,a in enumerate(X) for j,b in enumerate(X) if i<j)
 dom=[[a for a in pairs if all(compat(a,b,D(p,q)) for q,b in zip(U,X))] for p in O]
 assert all(dom)
 ok=check(dom)
 stats[ok]+=1
assert stats=={False:48}
print('independent covered-pair-domain contradiction',stats)
