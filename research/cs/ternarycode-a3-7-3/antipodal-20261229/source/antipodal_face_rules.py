"""Enumerate two reusable local support rules from sign geometry."""
from collections import Counter
from itertools import combinations,product,permutations
import json
V=set(range(5));T=list(combinations(V,3));bad=[]
for mask in range(1,1<<10):
 ts=[T[i] for i in range(10) if mask>>i&1]
 co=Counter(e for t in ts for e in combinations(t,2))
 if max(co.values())<=2 and sum(v==2 for v in co.values())>len(ts):bad.append(mask)
mn=[x for x in bad if not any(y&x==y and y!=x for y in bad)]
assert Counter(x.bit_count() for x in mn)=={4:5,5:60}
# independent matching feasibility via literal sign configurations with fixed 5-support
def neg(w):return tuple((-x)%3 for x in w)
def d(a,b):return sum(x!=y for x,y in zip(a,b))
def ok(a,b):return min(d(a,b),d(a,neg(b)))>=3
anchor=(1,1,1,1,1,0,0)
patterns=[]
for ts in mn:
 fam=[T[i] for i in range(10) if ts>>i&1];pools=[]
 for t in fam:
  ws=[]
  for ss in product((1,2),repeat=2):
   w=[0]*7
   for i,v in zip(t,(1,*ss)):w[i]=v
   if ok(w,anchor):ws.append(tuple(w))
  pools.append(ws)
 assert not any(all(ok(a,b) for a,b in combinations(q,2)) for q in product(*pools))
 patterns.append(fam)
print('65 minimal triangle violations verified with literal seven-trit distances')
F=[sorted(V-{i}) for i in range(5)];Ms=[]
for f in F:
 opts=[]
 for j in f[1:]:
  k,l=sorted(set(f)-{f[0],j});opts.append({f[0]:j,j:f[0],k:l,l:k})
 Ms.append(opts)
good=[m for m in product(*Ms[:4]) if all(m[i][j]!=m[j][i] for i,j in combinations(range(4),2))]
full=[m for m in product(*Ms) if all(m[i][j]!=m[j][i] for i,j in combinations(range(5),2))]
assert len(good)==len(full)==6 and {tuple(tuple(sorted(x.items())) for x in z) for z in good}=={tuple(tuple(sorted(x.items())) for x in z[:4]) for z in full}
def norm(m,p):return tuple(sorted((p[i],tuple(sorted(tuple(sorted((p[a],p[b]))) for a,b in x.items() if a<b))) for i,x in enumerate(m)))
assert {norm(good[0],p+(4,)) for p in permutations(range(4))}=={norm(m,tuple(range(5))) for m in good}
for M in good:
 W=[anchor]
 for m in M:
  pairs=sorted(tuple(sorted((a,b))) for a,b in m.items() if a<b);w=[0]*7
  for a in pairs[0]:w[a]=1
  for a in pairs[1]:w[a]=2
  W.append(tuple(w))
 assert all(ok(a,b) for a,b in combinations(W,2))
 for j in [5,6]:
  pool=[]
  for s in product((1,2),repeat=5):
   w=[0]*7
   for i,v in zip(list(range(5))+[j],(1,*s)):w[i]=v
   if all(ok(w,x) for x in W):pool.append(tuple(w))
  assert len(pool)==4 and not any(ok(a,b) for a,b in combinations(pool,2))
print('6 four-face assignments, unique extension, one S4 orbit, all double-six extensions impossible')
with open('/tmp/a373-face-rule-patterns.json','w') as f:json.dump(patterns,f)
