"""Independent integer dual replay: no LP solver. Verify each clique row
on literal words and each candidate coverage; integer floor below100.
"""
import json,itertools
from collections import Counter
F=list(itertools.product(range(3),repeat=7))
P=[list(map(int,l.split())) for l in open('/tmp/a373-alignment-batch-parents.txt').read().splitlines()[1:]]
R=json.load(open('/tmp/a373-aligned-multi-union.json'));K=list(itertools.combinations(range(7),5))
def hit(w,row):
 if row<2187:return sum(a!=b for a,b in zip(F[w],F[row]))<=1
 j,r=divmod(row-2187,243);a=0
 for x in K[j]:a=3*a+F[w][x]
 return a==r
n=0
for r in R:
 if r['status']!='LP excluded':continue
 q=sorted(set().union(*(set(P[i]) for i in r['parents'])));assert len(q)==r['n']
 scale=r['scale'];dual=r['dual'];assert all(isinstance(v,int) and v>=0 and 0<=j<2187+21*243 for j,v in dual)
 cov=Counter()
 for j,v in dual:
  S=[w for w in q if hit(w,j)]
  # Literal clique distance check independent of row theorem.
  assert all(sum(a!=b for a,b in zip(F[u],F[w]))<=2 for u,w in itertools.combinations(S,2))
  for w in S:cov[w]+=v
 assert all(cov[w]>=scale for w in q) and sum(v for j,v in dual)<100*scale
 n+=1
print('VERIFIED',n,'integer clique-cover exclusions of 63 total unions')
