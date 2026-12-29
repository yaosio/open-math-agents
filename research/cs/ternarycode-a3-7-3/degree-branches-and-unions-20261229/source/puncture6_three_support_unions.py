"""Construct diverse unions of three projected 99 supports; arbitrary
omitted colors permitted in the subsequent exact support solver."""
from itertools import product
import random
F=list(product(range(3),repeat=7))
def val(w):return sum(a*3**(len(w)-1-j) for j,a in enumerate(w))
T=[[val(w[:j]+w[j+1:]) for j in range(7)] for w in F]
S=[];seen=set()
with open('/tmp/a373-anchor458-combined-parents.txt') as f:
 n=int(f.readline())
 for l in f:
  A=list(map(int,l.split()))
  for j in range(7):
   m=sum(1<<T[w][j] for w in A)
   if m not in seen:seen.add(m);S.append(m)
assert len(S)==2210
L=[list(map(int,l.split())) for l in open('/tmp/a373-puncture6-support-union-candidates.txt')]
R=[];used=set();rng=random.Random(20261229)
for i in range(80,140):
 a=L[i];m0=sum(1<<x for x in a[5:]);assert m0==S[a[0]]|S[a[1]]
 sample=rng.sample(range(len(S)),min(300,len(S)));opts=[]
 for k in sample:
  if k in a[:2]:continue
  u=m0|S[k];n=u.bit_count()
  if 145<=n<=180 and u not in used:opts.append((abs(n-165),u,k))
 if not opts:continue
 _,u,k=min(opts);used.add(u);V=[x for x in range(729) if u>>x&1]
 R.append([a[0],a[1],len(V)-99,0,k,*V])
with open('/tmp/a373-puncture6-three-support-candidates.txt','w') as f:
 for a in R:f.write(' '.join(map(str,a))+'\n')
print('triple support unions',len(R))
