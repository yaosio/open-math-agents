"""Match the cubic exceptional sources using all head-edit phases,
excluding all candidate helpers which can be private rare repairs of
any normalized source outside the exceptional catalogue. Ordinary exact experiment, no claim of
safe global cycle labels or arbitrary-N matching.
"""
from generate_rare_collisions_linear import make,key,free
from generate_nohead import normalized_nohead
from collections import defaultdict,Counter
from functools import lru_cache
import sys,json,time
def rep(d):
 w=[0]
 for a in d[1:]:w.append((w[-1]-a)%5)
 return tuple(w)
def phases(d):
 w=rep(d);N=len(w)
 for r in range(N):yield w[r:]+tuple((a+1)%5 for a in w[:r])
def support(d):return sum(a!=0 for a in d)
def owners_of(h,exceptional):
 owners=set()
 N=len(h)
 for w in phases(h):
  if w[0]in w[1:]:continue
  for q in range(5):
   t=tuple((a+q)%5 for a in w)
   for I in (-1,0):
    # Unique lift of each tail residue into this 4-integer interval.
    vals={a%5:a for a in range(I,I+4)}
    if any(a not in vals for a in t[1:]):continue
    T=tuple(vals[a]for a in t[1:])
    A=N-sum(T)
    if not I<=A<=I+3 or A%5==t[0]:continue
    W=(A,)+T
    if I+3 in W and I in W and W.index(I+3)<len(W)-1-W[::-1].index(I):continue
    v=tuple(a%5 for a in W)
    if free(v):continue
    if key(v) not in exceptional:owners.add(key(v))
 return owners
def run(N,pats):
 st=time.monotonic()
 pairs={p for pat in pats for p in make(pat,N)}
 src=sorted(normalized_nohead(N)|{a for _,f,g in pairs for a in (f,g)})
 # Expand exceptional catalogue only when an exceptional source
 # has no available helper despite having one in the global graph.
 Eset=set(src);allopts={}
 def helper_opts(d):
  if d not in allopts:
   allopts[d]={key((a,)+w[1:]) for w in phases(d) for a in range(5) if a!=w[0] and free((a,)+w[1:])}
  return allopts[d]
 # Cache all rare owners independently of changing exceptions.
 inverse=lru_cache(None)(lambda h:owners_of(h,set()))
 for rnd in range(4):
  src=sorted(Eset);opts=[];H=set();expansion=set()
  for d in src:
   E=helper_opts(d)
   feasible={h for h in E if inverse(h)<=Eset}
   if E and not feasible:
    # Choose the helper requiring the smallest expansion, deterministic.
    h=min(E,key=lambda h:(len(inverse(h)-Eset),h))
    expansion.update(inverse(h)-Eset)
   opts.append(feasible);H.update(feasible)
  print('expansion round',rnd,'sources',len(src),'new',len(expansion),flush=True)
  if not expansion:break
  if rnd==3:break
  Eset.update(expansion)
 # Private-neighbor census, independent of matching.
 rev=Counter(h for E in opts for h in E)
 private=[sum(rev[h]==1 for h in E)for E in opts]
 print('private sources',sum(x>0 for x in private),'positive-degree without private',sum(bool(E) and not p for E,p in zip(opts,private)),'min positive private',min((x for x in private if x),default=0),'max helper degree',max(rev.values(),default=0),flush=True)
 # Repeatedly consume private helpers; if exhausted, the remaining
 # sources really need matching. This is an exact greedy reduction.
 remaining=set(i for i,E in enumerate(opts)if E);owners=defaultdict(set)
 for i in remaining:
  for h in opts[i]:owners[h].add(i)
 from collections import deque
 queue=deque(h for h,S in owners.items()if len(S)==1)
 peeled=0
 while queue:
  h=queue.popleft()
  if len(owners[h])!=1:continue
  i=next(iter(owners[h]))
  if i not in remaining:continue
  remaining.remove(i);peeled+=1
  for j in opts[i]:
   owners[j].discard(i)
   if len(owners[j])==1:queue.append(j)
 print('private peel',peeled,'remaining',len(remaining),flush=True)
 for i in sorted(remaining):print('Hall source',''.join(map(str,src[i])),'helpers',sorted(''.join(map(str,h))for h in opts[i]),flush=True)
 # Maximum bipartite matching via augmenting path.
 matched={}
 def aug(i,seen):
  for h in opts[i]:
   if h in seen:continue
   seen.add(h)
   if h not in matched or aug(matched[h],seen):matched[h]=i;return True
  return False
 count=0
 for i in sorted(range(len(src)),key=lambda i:len(opts[i])):
  count+=aug(i,set())
 used=set(matched.values());unmatched=[src[i]for i in range(len(src))if i not in used]
 nohelper=sum(not o for o in opts)
 print(N,'exception candidates',len(src),'helper count',len(H),'matched',count,'no helper',nohelper,'unmatched',len(unmatched),'max nonzeros unmatched',max(map(support,unmatched),default=0),'sec',round(time.monotonic()-st,3),'reservation tests',inverse.cache_info(),flush=True)
 print('unmatched nonzero skeleton histogram',Counter(tuple(x for x in d if x)for d in unmatched),flush=True)
 if N<=15:print('unmatched actual necklaces', [''.join(map(str,d))for d in unmatched],flush=True)
if __name__=='__main__':
 pats=json.load(open('rare_collision_patterns.json'))
 for N in map(int,sys.argv[1:]):run(N,pats)
