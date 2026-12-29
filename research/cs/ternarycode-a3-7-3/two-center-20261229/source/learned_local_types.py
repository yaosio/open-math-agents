"""Generalize exact small sign cores beyond the complete size<=5 atlas."""
import json,itertools,sys,time
from functools import lru_cache
from collections import defaultdict,Counter
j=json.load(open(sys.argv[1]));cats=j['cats'];slots=j['slots'];R={x:cats[k] for k,x,sg in slots};D=defaultdict(list)
for k,x,sg in slots:D[k].append(x)
lookup={(tuple(p),u):i for i,(p,u,s,t) in enumerate(cats)}
@lru_cache(None)
def pool(x):
 p,u,*_=R[x];W=[]
 for s in itertools.product((1,2),repeat=u.bit_count()):
  w=[0]*4
  for i,a in zip([i for i in range(4) if u>>i&1],s):w[i]=a
  W.append(tuple(p)+tuple(w))
 return W
@lru_cache(None)
def compat(x,y):
 return [sum(1<<j for j,v in enumerate(pool(y)) if sum(a!=b for a,b in zip(u,v))>=3) for u in pool(x)]
def possible(Q,limit=100000):
 Q=tuple(Q);Ps=tuple((1<<len(pool(x)))-1 for x in Q);nodes=0
 def rec(Q,Ps):
  nonlocal nodes
  nodes+=1
  if nodes>limit:raise TimeoutError
  if not Q:return True
  if min(Ps)==0:return False
  i=min(range(len(Q)),key=lambda i:Ps[i].bit_count())
  x=Q[i];p=Ps[i];others=Q[:i]+Q[i+1:];opp=Ps[:i]+Ps[i+1:]
  while p:
   b=p&-p;p^=b;u=b.bit_length()-1
   new=tuple(v&compat(x,y)[u] for y,v in zip(others,opp))
   if rec(others,new):return True
  return False
 try:return rec(Q,Ps)
 except TimeoutError:return None
def canon(q):
 # Use row permutation only for <=7 words; larger cores retain a verified representative.
 if len(q)>7:return None
 rows=[R[x] for x in q];k=len(rows);best=None
 for p in itertools.permutations(range(k)):
  a=[]
  for c in range(3):
   d={};v=0
   for i in p:
    x=rows[i][0][c]
    if x not in d:d[x]=len(d)
    v=v*3+d[x]
   a.append(v)
  b=[sum(1<<r for r,i in enumerate(p) if rows[i][1]>>c&1) for c in range(4)]
  z=tuple(sorted(a)+sorted(b))
  if best is None or z<best:best=z
 return best
def expand(q):
 rows=[R[x] for x in q];k=len(q);p0=[tuple(row[0][c] for row in rows) for c in range(3)]
 opts=[]
 for col in p0:
  v={a:i for i,a in enumerate(sorted(set(col)))}
  opts.append([tuple(a[v[x]] for x in col) for a in itertools.permutations(range(3),len(v))])
 P=set()
 for q in itertools.product(*opts):
  for r in itertools.permutations(range(3)):P.add(tuple(tuple(q[i][j] for i in r) for j in range(k)))
 U=set()
 for q in itertools.permutations(range(4)):U.add(tuple(sum(1<<i for i,c in enumerate(q) if row[1]>>c&1) for row in rows))
 out=set()
 for p in P:
  for u in U:
   ci=[lookup.get((a,b),-1) for a,b in zip(p,u)]
   if -1 in ci:continue
   freq=Counter(ci)
   if any(v>len(D[x]) for x,v in freq.items()):continue
   out.add(tuple(sorted(D[x][v-1] for x,v in freq.items())))
 return out
records=json.load(open('/tmp/a373-sample-refutations.json'));seen=set();known=set(map(tuple,json.load(open('/tmp/a373-local-atlas-clauses.json'))));new=set();out=[]
for rec in records:
 t=time.monotonic();q=rec['core']
 if possible(q)!=False:
  print(rec['sample'],'literal budget capped',len(q),flush=True);continue
 # Greedy deletion yields inclusion-minimal if all feasible checks terminate.
 while True:
  dead=False
  for x in q:
   s=[y for y in q if y!=x]
   if possible(s)==False:q=s;dead=True;break
  if not dead:break
 c=canon(q)
 if c is not None and c in seen:continue
 if c is not None:seen.add(c)
 Q=expand(q);start=len(new)
 for t0 in Q:
  if not any(t in known for k in range(1,min(5,len(t0))+1) for t in itertools.combinations(t0,k)):new.add(t0)
 out.append(dict(q=q,new=len(new)-start,canonical=c))
 print(rec['sample'],'minimal',len(q),'new clauses',len(new)-start,'seconds',round(time.monotonic()-t,3),flush=True)
json.dump(sorted(new),open('/tmp/a373-learned-local-types.json','w'));json.dump(out,open('/tmp/a373-learned-local-reps.json','w'),indent=2)
print('total learned higher-order exclusions',len(new),'reps',len(out),flush=True)
