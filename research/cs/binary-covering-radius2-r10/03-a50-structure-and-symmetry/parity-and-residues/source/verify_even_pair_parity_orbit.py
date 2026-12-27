from odd_pair_parity import *
from collections import defaultdict
import random
rng=random.Random(251)
def cent(v):
 x=0
 for a in elems(v):x^=a
 return x
def apply_linear(v,p):return sum(1<<p[a] for a in elems(v))
for r in range(2,10):
 n=1<<r
 for _ in range(100):
  A=sum(1<<v for v in rng.sample(range(n),rng.randrange(2,n,2)))
  sigma=cent(A)
  if not sigma:continue
  j=sigma.bit_length()-1
  p=[(x&~((1<<j)|(1<<(r-1))))|(((x>>j)&1)<<(r-1))|(((x>>(r-1))&1)<<j) if j!=r-1 else x for x in range(n)]
  a=apply_linear(A,p);m=n//2;f0=a&((1<<m)-1);f1=a>>m
  assert f0.bit_count()%2 and f1.bit_count()%2
  g=sum(1<<i for i in rng.sample(range(m),rng.randrange(1,m,2)))
  h=mul(f0,g)|(mul(f1,g)<<m)
  # cheaper direct cross identity and same Q validation below
  assert q(a)==q(h)
  assert mul(f0,h&((1<<m)-1))==g
 print('PASS nonzero-centroid even orbit dimension',r)
