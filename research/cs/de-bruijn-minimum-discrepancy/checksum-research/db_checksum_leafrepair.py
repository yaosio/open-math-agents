"""Checksum-normalized forced/helper matching and seeded greedy joining.
Uses the known small variable-buffer core and exceptional paths from an
existing terminal witness; all other ordinary colors/joins are
reconstructed. No claim of universal validity. Independent checker
required for a completed witness."""
import json,sys,itertools,collections,heapq,random,time
from functools import lru_cache
from db_A_pair_gadget import encode,decode
# imports safe: only functions before command loop
exec(open('db_lifted_checksum_matching.py').read().split('def go(n):')[0])
def solve(n,trial):
 start=time.monotonic();rng=random.Random(trial);m=5**(n-1)
 old=json.load(open(f'dbterminal-pruned-{n}-5.json'));core=old['core'];C=len(core['cycles'])
 @lru_cache(None)
 def K(s):return key(tuple(decode(s,n)))
 coreid={int(s):i for i,q in enumerate(core['cycles'])for s in q}
 corekeys={K(s)for s in coreid}
 oid={K(s):i for i,(s,z)in enumerate(old['ordinary'],C)}
 def oldid(s):return coreid[s] if s in coreid else oid[K(s)]
 keys={key(w)for w in itertools.product(range(3),repeat=n)}
 forced=keys-corekeys
 src=sorted(forced);fs={};edges=[];opts={}
 for k in src:
  arr=[]
  for d in {liftphase(d)for d in lifts(k)}:
   for v in range(1,5):
    e=canon(((d[0]-v)%5,(d[1]+v)%5)+d[2:])
    if e not in keys and e not in corekeys:
     fs.setdefault(e,len(fs));arr.append(fs[e]);opts[(k,e)]=v
  edges.append(tuple(set(arr)))
 owners=[-1]*len(fs);match=[-1]*len(src)
 def aug(i,seen):
  for j in edges[i]:
   if j in seen:continue
   seen.add(j)
   if owners[j]<0 or aug(owners[j],seen):
    owners[j]=i;match[i]=j;return True
  return False
 for i in sorted(range(len(src)),key=lambda i:len(edges[i])):aug(i,set())
 reverse={v:k for k,v in fs.items()}
 pairs={k:reverse[match[i]]for i,k in enumerate(src)if match[i]>=0}
 miss=forced-set(pairs)
 root=coreid[0];parent={};edge={}
 for s,t in old['swaps']:
  x,y=oldid(s),oldid(t);parent[y]=x;edge[y]=(s,t)
 keep={root};todo=[]
 def mark(i):
  while i not in keep:
   keep.add(i);todo.append(i);i=parent[i]
 for i in range(C):mark(i)
 for k in miss:mark(oid[k])
 for s in coreid:
  for b in range(5):mark(oldid(b*m+s%m))
 ps=[5**j for j in range(n)]
 pos=0
 def closure():
  nonlocal pos
  while pos<len(todo):
   o=todo[pos];pos+=1
   if o<C:continue
   s,z=old['ordinary'][o-C]
   if sum(abs(v-1)for v in z)<=2:continue
   for p in ps:
    a=s//p%5
    for b in range(5):mark(oldid(s+(b-a)*p))
 closure()
 def starparam(z):
  if z==[1]*5:return (0,0)
  if sum(abs(v-1)for v in z)==2:return (z.index(2),z.index(0))
  return None
 # A matched helper already seeded with incompatible depth cannot be reassigned.
 for x,y in pairs.items():
  if y in oid and oid[y] in keep:
   z=old['ordinary'][oid[y]-C][1];param=starparam(z)
   if param is None or (param[1]-param[0])%5!=opts[x,y]:mark(oid[x])
 closure()
 chosen={K(s):(s,z)for i,(s,z)in enumerate(old['ordinary'],C)if i in keep}
 swaps=[[s,t]for s,t in old['swaps']if oldid(t)in keep]
 remaining=forced-set(chosen)
 # Set of uncommitted reserved helper colors (relative depth).
 reserve={pairs[x]:(x,opts[x,pairs[x]])for x in remaining if x in pairs}
 print(n,trial,'forced',len(forced),'initial seed',len(keep),'remaining',len(remaining),'unmatched',len(miss),'helpers',len(reserve),'sec',round(time.monotonic()-start,2),flush=True)
 @lru_cache(None)
 def links(d):
  A={}
  for i in range(n):
   q=d[i:]+d[:i]
   for v in range(1,5):
    e=canon(((q[0]-v)%5,(q[1]+v)%5)+q[2:])
    if e!=d:A.setdefault((e,v),i)
  return A
 # Restrict ordinary connectors to one-edit free neighbors of forced.
 allowed=set(forced)|set(chosen)
 for k in forced:allowed.update(e for e,v in links(k))
 heap=[];seq=0
 def offer(d):
  nonlocal seq
  p=starparam(chosen[d][1])
  if p is None:return
  anchor,depth=p
  for (e,v),i in links(d).items():
   if e in chosen or e in corekeys or e not in allowed:continue
   new=(depth+v)%5
   if e in forced and new!=anchor:continue
   if e in reserve and reserve[e][0] in remaining and (new-anchor)%5!=reserve[e][1]:continue
   prior=0 if e in forced else 1 if e in reserve and reserve[e][0] in remaining else 2
   seq+=1;heapq.heappush(heap,(prior,rng.random(),seq,d,e,v,i,anchor,depth,new))
 for d in list(chosen):offer(d)
 seed_keys=set(chosen)
 def attach(d,e,v,i,anchor,depth,new):
  q=d[i:]+d[:i];x=list(rep(q))
  shift=(depth-1-x[0])%5;x=[(a+shift)%5 for a in x];y=x.copy();y[0]=(y[0]+v)%5
  sx,sy=encode(x),encode(y)
  assert K(sx)==d and K(sy)==e
  z=[1+(a==anchor)-(a==new)for a in range(5)]
  zz=chosen[d][1].copy();zz[(x[0]+1)%5]+=1;zz[(y[0]+1)%5]-=1;assert zz==z
  chosen[e]=(sy,z);swaps.append([sx,sy]);remaining.discard(e);offer(e)
 def grow():
  while heap and remaining:
   _,_,_,d,e,v,i,anchor,depth,new=heapq.heappop(heap)
   if e in chosen:continue
   if e in reserve and reserve[e][0] in remaining and (new-anchor)%5!=reserve[e][1]:continue
   if e in forced and new!=anchor:continue
   attach(d,e,v,i,anchor,depth,new)
 grow()
 # Leaf-color repair. Reattach a movable free leaf through a different
 # legal parent, so its blocked matched helper gets required depth.
 for attempt in range(100):
  if not remaining:break
  children=collections.Counter(K(s)for s,t in swaps if s not in coreid)
  parent_idx={K(t):i for i,(s,t)in enumerate(swaps)if t not in coreid}
  old=len(remaining)
  for x in sorted(remaining):
   h=pairs.get(x)
   if h is None or h in chosen:continue
   dh=opts[x,h]
   for (d,rv),_ in links(h).items():
    if d not in chosen or d in seed_keys or d in forced or children[d]:continue
    # d->h voltage opposite of rv
    v=(-rv)%5;want=(dh-v)%5
    if d in reserve and reserve[d][0] in remaining and reserve[d][1]!=want:continue
    found=None
    for (p,rv2),_ in links(d).items():
     if p not in chosen or p==d:continue
     pp=starparam(chosen[p][1])
     if pp is None:continue
     an,dep=pp;v2=(-rv2)%5
     if (dep+v2-an)%5==want:
      found=(p,v2,links(p)[d,v2],an,dep,(dep+v2)%5);break
    if found:
     # remove obsolete leaf edge; append a new one from known parent
     idx=parent_idx[d];s0,t0=swaps[idx]
     # swapped edges use same helper key; new order safe because it is a leaf
     swaps.pop(idx);del chosen[d]
     p,v2,i2,an,dep,nw=found
     attach(p,d,v2,i2,an,dep,nw)
     attach(d,h,v,links(d)[h,v],an,nw,(nw+v)%5)
     # avoid stale heap items referring to d with old color
     heap.clear();offer(d);offer(h);grow()
     break
   if x not in remaining:break
  print(n,trial,'leaf repair',attempt,old,'->',len(remaining),flush=True)
  if len(remaining)==old:break
 print(n,trial,'remaining',len(remaining),'total chosen',C+len(chosen),'sec',round(time.monotonic()-start,2),flush=True)
 if not remaining:
  out={'n':n,'core':core,'ordinary':list(chosen.values()),'swaps':swaps}
  # core seed parent order preserved because initial swaps are old tree subset.
  name=f'dbterminal-checksum-{n}-5.json';json.dump(out,open(name,'w'))
  return True
 return False
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
  for t in range(3):
   if solve(n,t):break
