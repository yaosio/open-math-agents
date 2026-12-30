"""Exact coordinate/symbol automorphism centralizer, induced on valid orbits."""
from itertools import product, permutations, combinations
import sys
P=list(permutations(range(3))); pi=[3,4,2,1,0,5,6]; ss=[5,5,4,2,2,3,0]
W=list(product(range(3),repeat=7))
def transform(w,p,h):
 y=[0]*7
 for i in range(7):y[p[i]]=h[i][w[i]]
 return tuple(y)
def mul(a,b):return tuple(a[b[i]] for i in range(3))
def inv(a):return tuple(a.index(i) for i in range(3))
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
Q=[]; seen=set()
for w in W:
 if w in seen:continue
 o=[];v=w
 while v not in o:o.append(v);v=transform(v,pi,[P[i] for i in ss])
 seen.update(o)
 if all(hd(a,b)>=3 for a,b in combinations(o,2)):Q.append(o)
assert len(Q)==108
I={x:i for i,o in enumerate(Q) for x in o}
group=set();cnt=0
for p in permutations(range(7)):
 if any(p[pi[i]]!=pi[p[i]] for i in range(7)):continue
 for a,b,c,d in product(P,repeat=4):
  H=[None]*7;H[0]=a;H[2]=b;H[5]=c;H[6]=d
  for i in (0,3,1,4):
   r=mul(mul(P[ss[p[i]]],H[i]),inv(P[ss[i]]))
   if H[pi[i]] is None:H[pi[i]]=r
   elif H[pi[i]]!=r:break
  else:
   if all(mul(H[i],P[ss[i]])==mul(P[ss[p[i]]],H[i]) for i in (2,5,6)):
    m=tuple(I[transform(o[0],p,H)] for o in Q)
    assert len(set(m))==108
    assert all(len(Q[i])==len(Q[j]) for i,j in enumerate(m))
    cnt+=1;group.add(m)
print('centralizer',cnt,'induced permutations',len(group),file=sys.stderr)
print(len(group))
for m in sorted(group):print(*m)
