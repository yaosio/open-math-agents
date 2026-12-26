"""Deterministic local three-edit rewrite rules: for a normalized
head marker 3, use a pair sum determined solely by rest of tail.
The two marker colors are then globally consistent, except aliases
among non-rich reps (handled by a canonical representative). Graph
counts are exact for this chosen rule family, not existential bounds."""
import itertools,sys,collections,time
def key(w):
 p=[(w[-1]-w[0]-1)%5]+[(a-b)%5 for a,b in zip(w,w[1:])]
 return min(tuple(p[i:]+p[:i])for i in range(len(w)))
def go(n):
 start=time.perf_counter()
 ks={};ids=[]
 def ID(w):
  k=key(w)
  if k not in ks:ks[k]=len(ids);ids.append(w)
  return ks[k]
 W={w:ID(w)for w in itertools.product(range(3),repeat=n)}
 # marker aliases; only permit unique representative (direct exact census).
 marks={};aliases=set()
 for tail in itertools.product(range(3),repeat=n-1):
  if set(tail)!={0,1,2}:continue
  w=(3,)+tail;k=key(w)
  if k in marks:aliases.add(k)
  marks[k]=tail
 free={tail for k,tail in marks.items() if k not in aliases}
 # group by rest and pair sum, tie together compatible forced orbits
 G=[];R=list(itertools.product(range(3),repeat=n-2))
 for rest in R:
  for S in (1,2,3):
   arr=[W[(S-b,b)+rest]for b in range(3)if 0<=S-b<=2 and (b,)+rest in free]
   if len(set(arr))>1:G.append((rest,S,arr))
 # note grouping by rest ensures intermediate marker color depends only on rest.
 def trial(fn):
  p=list(range(len(ks)))
  def root(x):
   while p[x]!=x:p[x]=p[p[x]];x=p[x]
   return x
  c=0
  for rest,S,arr in G:
   if S!=fn(rest):continue
   for x in arr[1:]:
    a,b=root(x),root(arr[0])
    if a!=b:p[a]=b;c+=1
  comps=collections.Counter(root(i)for i in range(len(ks)))
  return max(comps.values()),len(comps),c
 rules=[('fixed'+str(i),lambda r,i=i:i)for i in (1,2,3)]
 for perm in itertools.permutations((1,2,3)):
  rules.extend([('front'+str(perm),lambda r,p=perm:p[r[0]]),('back'+str(perm),lambda r,p=perm:p[r[-1]]),('sum'+str(perm),lambda r,p=perm:p[sum(r)%3])])
 # select pair sum maximizing cross-component gain greedily, rest independent.
 p=list(range(len(ks)))
 def root(x):
  while p[x]!=x:p[x]=p[p[x]];x=p[x]
  return x
 gg=collections.defaultdict(list)
 for rest,S,arr in G:gg[rest].append((S,arr))
 for rep in range(3):
  p[:]=range(len(p))
  import random
  rs=list(gg);random.Random(rep).shuffle(rs)
  for r in rs:
   S,arr=max(gg[r],key=lambda a:len({root(x)for x in a[1]}))
   for x in arr[1:]:p[root(x)]=root(arr[0])
  comps=collections.Counter(root(i)for i in range(len(ks)));rules.append(('greedy'+str(rep),None))
  print(n,'greedy',rep,'largest',max(comps.values()),'components',len(comps),flush=True)
 best=sorted((trial(fn),name)for name,fn in rules if fn is not None)[-5:]
 print(n,'forced',len(ks),'unique free markers',len(free),'aliases',len(aliases),'candidate groups',len(G),'best',best,'sec',round(time.perf_counter()-start,2),flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):go(n)
