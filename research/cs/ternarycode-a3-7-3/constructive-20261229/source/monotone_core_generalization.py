"""Coarsening prefix partitions/zeroing a whole suffix column preserves sign impossibility."""
import json,itertools,sys,time
from pathlib import Path
from functools import lru_cache
from collections import Counter,defaultdict
j=json.load(open('/tmp/a373-two-center-board.slots'));cats=j['cats'];slots=j['slots'];R={x:cats[k] for k,x,v in slots};D=defaultdict(list)
for k,x,v in slots:D[k].append(x)
lookup={(tuple(p),u):i for i,(p,u,s,t) in enumerate(cats)}
@lru_cache(None)
def pool(row):
 p,u=row;out=[]
 for sig in itertools.product((1,2),repeat=u.bit_count()):
  w=[0]*4
  for i,v in zip([i for i in range(4) if u>>i&1],sig):w[i]=v
  out.append(tuple(p)+tuple(w))
 return out
@lru_cache(None)
def compat(a,b):
 return [sum(1<<j for j,v in enumerate(pool(b)) if sum(x!=y for x,y in zip(u,v))>=3) for u in pool(a)]
def possible(rows,limit=30000):
 rows=list(rows);P=[(1<<len(pool(x)))-1 for x in rows];nodes=0
 def rec(Q,Ps):
  nonlocal nodes
  nodes+=1
  if nodes>limit:raise TimeoutError
  if not Q:return True
  if min(Ps)==0:return False
  i=min(range(len(Q)),key=lambda i:Ps[i].bit_count());x=Q[i];p=Ps[i];other=Q[:i]+Q[i+1:];opp=Ps[:i]+Ps[i+1:]
  while p:
   b=p&-p;p^=b;u=b.bit_length()-1
   if rec(other,[v&compat(x,y)[u] for y,v in zip(other,opp)]):return True
  return False
 try:return rec(rows,P)
 except TimeoutError:return None
def normalize(rows):return tuple(sorted(rows))
def coarse(rows):
 out=set()
 for j in range(3):
  for a,b in itertools.combinations(sorted({p[j] for p,u in rows}),2):
   out.add(normalize([(tuple(a if i==j and x==b else x for i,x in enumerate(p)),u) for p,u in rows]))
 for j in range(4):
  if any(u>>j&1 for p,u in rows):out.add(normalize([(p,u&~(1<<j)) for p,u in rows]))
 return out
def pair_possible(rows):
 return all(sum(x!=y for x,y in zip(a,b))+(s|t).bit_count()>=3 for (a,s),(b,t) in itertools.combinations(rows,2))
def expand(rows):
 k=len(rows);p0=[tuple(row[0][c] for row in rows) for c in range(3)];opts=[]
 for col in p0:
  v={a:i for i,a in enumerate(sorted(set(col)))}
  opts.append([tuple(a[v[x]] for x in col) for a in itertools.permutations(range(3),len(v))])
 P=set();U=set()
 for q in itertools.product(*opts):
  for r in itertools.permutations(range(3)):P.add(tuple(tuple(q[i][j] for i in r) for j in range(k)))
 for q in itertools.permutations(range(4)):U.add(tuple(sum(1<<i for i,c in enumerate(q) if row[1]>>c&1) for row in rows))
 out=set()
 for p in P:
  for u in U:
   ids=[lookup.get((a,b),-1) for a,b in zip(p,u)]
   if -1 in ids:continue
   f=Counter(ids)
   if any(n>len(D[x]) for x,n in f.items()):continue
   out.add(tuple(sorted(D[x][n-1] for x,n in f.items())))
 return out
known=set(map(tuple,json.load(open('/tmp/a373-local-atlas6-clauses.json'))));new=set();reps=set();sources=[]
for path in ['/tmp/a373-localmaster-manifest.json','/tmp/a373-localmaster-more-manifest.json']:
 if not Path(path).exists():continue
 for rec in json.load(open(path)):
  if len(rec['minimized'])<=16:sources.append(rec['minimized'])
for q in sources:
 rows=normalize([(tuple(R[x][0]),R[x][1]) for x in q])
 if possible(rows) is not False:continue
 known|=expand(rows)
 for r in coarse(rows):
  if not pair_possible(r):continue
  # Coarsening is automatically impossible; minimize by literal check.
  r=list(r)
  while len(r)>6:
   deleted=False
   for i in range(len(r)):
    cand=r[:i]+r[i+1:]
    if possible(cand) is False:r=cand;deleted=True;break
   if not deleted:break
  if len(r)<=6:continue
  r=normalize(r)
  if r in reps:continue
  reps.add(r);a=expand(r)-known-new
  new|=a
  print('from',len(q),'coarsened core',len(r),'new',len(a),'total',len(new),flush=True)
json.dump(sorted(new),open('/tmp/a373-monotone-cuts.json','w'))
print('total',len(new),'coarsened representatives',len(reps),flush=True)
