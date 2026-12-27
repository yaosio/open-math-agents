#!/usr/bin/env python3
"""Generate F4^4 scalar+diagonal order3 projective orbit contributions."""
import itertools,collections,json,pathlib
root=pathlib.Path(__file__).parent
def mul(a,b):
 r=0
 while b:
  if b&1:r^=a
  b>>=1;a<<=1
  if a&4:a^=7
 return r
def scale(v,a):return sum(mul((v>>(2*i))&3,a)<<(2*i) for i in range(4))
def rep(v):return min(scale(v,a) for a in (1,2,3))
def g(v,e=(0,0,1,1)):
 return sum(mul((v>>(2*i))&3,[1,2,3][e[i]])<<(2*i) for i in range(4))
P=sorted({rep(v) for v in range(1,256)})
assert len(P)==85
R=set(P);orbits=[]
while R:
 a=min(R);O={a,rep(g(a)),rep(g(g(a)))};assert O<=R;R-=O;orbits.append(sorted(O))
orbits.sort(key=lambda o:(len(o),o))
print('orbits',collections.Counter(map(len,orbits)),flush=True)
F=[sorted({scale(x,a) for x in O for a in (1,2,3)}) for O in orbits]
idx={x:i for i,O in enumerate(F) for x in O};assert len(idx)==255
N=len(F);I=[O[0] for O in F]
W=[]
for i in range(N):
 row=[]
 for j in range(N):
  if i==j: m=collections.Counter(x^y for x,y in itertools.combinations(F[i],2))
  else:m=collections.Counter(x^y for x in F[i] for y in F[j])
  c=[m[q] for q in I]
  assert all(m[x]==c[idx[x]] for x in range(1,256))
  row.append(c)
 W.append(row)
json.dump({'orbits':orbits,'physical':F},open(root/'agent-projective48-22-orbits.json','w'))
with open(root/'agent-projective48-22-orbits.txt','w') as f:
 print(N,file=f);print(*map(len,orbits),file=f)
 for row in W:
  for c in row:print(*c,file=f)
