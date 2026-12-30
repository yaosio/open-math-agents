"""Exact up-to-two broken order12 orbits; group partials by weight and
intersection constraints on full-orbit clique. No code-level symmetry assumption beyond this scope.
"""
from itertools import product,permutations,combinations
from collections import defaultdict,Counter
from pathlib import Path
import time,sys
# Load exact prefix catalog and helpers, but do not run one-break driver.
exec(open('order12_break1_clique.py').read().split('raw=0;unique=')[0])
t=time.monotonic();raw=0;groups=defaultdict(list)
for i,o in enumerate(O):
 for k in range(1,len(o)):
  for p in combinations(o,k):
   if any(hd(a,b)<3 for a,b in combinations(p,2)):continue
   raw+=1;m=allmask
   for a in p:m&=allow[a]
   groups[k,m].append((i,tuple(p)))
print('all partials',raw,'groups',len(groups),'sizes',dict(Counter(k for k,m in groups)),'secs',time.monotonic()-t,flush=True)
# Group-pair feasibility ignores cross-partial conflicts until full-orbit
# weighted clique feasible; this is safe because both parts must be feasible.
exec(open('order12_break1_clique.py').read().split('def colors(mask):')[1].split('# Sort by slack')[0].join(['def colors(mask):','']))
from functools import lru_cache
@lru_cache(None)
def sumw(m):return sum(weights[i] for i in range(len(Q)) if m>>i&1)
items=sorted(groups);cand={};nraw=0;weightreject=0
for a,(k,m) in enumerate(items):
 for l,n in items[a:]:
  if (k+l)%3!=1:continue
  nraw+=1;r=m&n;w=k+l
  if w+sumw(r)<100:weightreject+=1;continue
  # Preserve distinct possible group pairs under same full clique query.
  cand.setdefault((w,r),[]).append(((k,m),(l,n)))
print('group pairs',nraw,'sum weight rejects',weightreject,'unique remaining clique queries',len(cand),flush=True)
colorrej=0;queries=[]
for (w,m),pairs in cand.items():
 c=colors(m)[2]
 if w+c<100:colorrej+=1;continue
 queries.append((w+c-100,w,m,pairs))
print('color rejects',colorrej,'clique queries',len(queries),flush=True)
no={};nodes=0;cap=False;deadline=time.monotonic()+float(sys.argv[1] if len(sys.argv)>1 else 120);fullpasses=0;cross=0
# As original one-break search, exact weighted compatibility clique.
def search(mask,target,path):
 global nodes,cap
 nodes+=1
 if nodes%4096==0 and time.monotonic()>deadline:cap=True;return None
 if target<=0:return path
 if not mask or no.get(mask,10**9)<=target:return None
 order,bounds,ub=colors(mask)
 if ub<target:no[mask]=min(no.get(mask,10**9),target);return None
 orig=mask
 for j,b in reversed(list(zip(order,bounds))):
  if b<target:break
  ans=search(mask&A[j],target-weights[j],path+[j])
  if ans is not None:return ans
  if cap:return None
  mask&=~(1<<j)
 no[orig]=min(no.get(orig,10**9),target);return None
found=False
for i,(_,w,m,pairs) in enumerate(sorted(queries)):
 if time.monotonic()>deadline:cap=True;break
 ans=search(m,100-w,[])
 if cap:break
 if ans is None:continue
 fullpasses+=1
 for a,b in pairs:
  for j,p in groups[a]:
   for k,q in groups[b]:
    if j==k:continue
    cross+=1
    if any(hd(x,y)<3 for x in p for y in q):continue
    v=list(p)+list(q)+[x for j in ans for x in Q[j]];assert len(v)>=100 and len(set(v))==len(v) and all(hd(a,b)>=3 for a,b in combinations(v,2));v=v[:100];Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,x)) for x in v)+'\n');found=True;print('VERIFIED ANSWER',len(v),'nodes',nodes,flush=True);break
   if found:break
  if found:break
 if found:break
print('END checked',i+1 if queries else 0,'of',len(queries),'clique nodes',nodes,'full passes',fullpasses,'cross checks',cross,'capped',cap,'answer',found,'secs',time.monotonic()-t,flush=True)
