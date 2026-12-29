"""Independent BFS covering all 116401 coordinate-normalized quadruples by generators of outlier permutations/reanchoring."""
from itertools import product
from collections import deque
W=list(product(range(3),repeat=6));zero=(0,)*6;d=lambda a,b:sum(x!=y for x,y in zip(a,b));O=[w for w in W if sum(w)%3!=1 and d(w,zero)>=3];Z=sorted({tuple(sorted(w)) for w in O});raw=set()
for z in Z:
 for w in O:
  if d(w,z)<3 or any(z[i]==z[i+1] and w[i]>w[i+1] for i in range(5)):continue
  for v in O:
   if d(v,z)<3 or d(v,w)<3 or any(z[i]==z[i+1] and w[i]==w[i+1] and v[i]>v[i+1] for i in range(5)):continue
   raw.add(tuple(zip(z,w,v)))
assert len(raw)==116401
R={tuple(zip(*(tuple(map(int,x)) for x in l.split()))) for l in open('/tmp/a373-four-outlier-profiles.txt')};assert len(R)==5201 and R<=raw
n=0
while raw:
 k=raw.pop();seen={k};Q=deque([k]);
 while Q:
  v=Q.popleft();z,w,u=tuple(zip(*v));s=sum(z)%3;sgn=1 if s==0 else 2
  # generators: swap later outliers, swap first two with reanchoring and sign correction.
  imgs=[tuple(sorted((b,a,c) for a,b,c in v)),tuple(sorted((a,c,b) for a,b,c in v)),tuple(sorted((((-a)*sgn)%3,((b-a)*sgn)%3,((c-a)*sgn)%3) for a,b,c in v))]
  for t in imgs:
   if t not in seen:seen.add(t);Q.append(t)
 assert len(seen&R)==1;raw-=seen;n+=1
print('VERIFIED every coordinate profile in exactly one of',n,'orbits')
