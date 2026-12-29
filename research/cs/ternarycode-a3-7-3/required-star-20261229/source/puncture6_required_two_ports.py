"""A necessary second shared signed port at a degree>=7 root.
Classify minimal extensions of the normalized shared-port triangle,
up to its pointwise root/set stabilizer. No claim every pattern extends.
"""
from itertools import combinations,permutations,product
from collections import Counter
import json
def digs(x):return tuple(x//3**j%3 for j in range(5,-1,-1))
def idx(w):
 v=0
 for a in w:v=3*v+a
 return v
F=[digs(x) for x in range(729)]
def d(x,y):return sum(a!=b for a,b in zip(F[x],F[y]))
def ports(A):
 c=Counter((j,a) for x in A for j,a in enumerate(F[x]) if a)
 return sum(v==2 for v in c.values()),max(c.values(),default=0)
def valid(A):
 if any(d(x,y)<2 for x,y in combinations(A,2)):return False
 t,m=ports(A)
 if m>2:return False
 return any(all(d(x,y)!=2 or c[i]!=c[j] for (i,x),(j,y) in combinations(enumerate(A),2)) for c in product(range(2),repeat=len(A)))
def canon(A):
 best=None
 for swap in (False,True):
  for perm in permutations((3,4,5)):
   p=(0,2,1,*perm) if swap else (0,1,2,*perm)
   for signs in product((1,2),repeat=3):
    s=(1,1,1,*signs)
    q=tuple(sorted(idx(tuple(F[x][p[j]]*s[j]%3 for j in range(6))) for x in A))
    if best is None or q<best:best=q
 return best
N=[x for x in range(729) if d(0,x)==2 and x not in (270,324)]
A=[270,324];small=[];big=[]
for x in N:
 q=A+[x]
 if valid(q) and ports(q)[0]>=2:small.append(tuple(sorted(q)))
S=set(small)
for x,y in combinations(N,2):
 q=A+[x,y]
 if tuple(sorted(A+[x])) in S or tuple(sorted(A+[y])) in S:continue
 if valid(q) and ports(q)[0]>=2:big.append(tuple(sorted(q)))
cs=sorted({canon(A) for A in small});cb=sorted({canon(A) for A in big})
print('minimal three-neighbor supports',len(small),'stabilizer classes',len(cs))
print('minimal four-neighbor supports',len(big),'stabilizer classes',len(cb))
json.dump({'three':cs,'four':cb},open('/tmp/a373-puncture6-required-two-ports.json','w'))
