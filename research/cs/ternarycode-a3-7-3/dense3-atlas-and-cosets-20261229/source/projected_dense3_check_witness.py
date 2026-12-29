"""Independent direct check of each positive CSP witness and classification key."""
import itertools,sys
F=list(itertools.product(range(3),repeat=3));count=0
exp={(int(k),int(m)):int(r) for k,m,r in map(str.split,open(sys.argv[1]))}
seen=set()
for l in open(sys.argv[2]):
 k,m,r,*S=map(int,l.split());assert exp[k,m]==r and (k,m) not in seen;seen.add((k,m))
 if r==20:continue
 W=[F[i] for i in range(27) if m>>i&1];assert len(S)==len(W)==k
 V=[(a//3,a%3)+w for a,w in zip(S,W)];assert all(0<=a<=8 for a in S);Q=set(V)
 for x,y in itertools.combinations(V,2):
  d=sum(a!=b for a,b in zip(x,y));assert d>=3
  if d==3:assert tuple(a if a==b else 3-a-b for a,b in zip(x,y)) not in Q
 count+=1
assert seen==set(exp)
print('independently verified all SAT witnesses',count)
