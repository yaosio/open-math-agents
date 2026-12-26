"""Lift five free orbit voltage corridors by zero-padding twisted
difference necklaces. Only O(n) candidates per orbit, not all words."""
import collections,itertools,sys
K=5
def canon(d):return min(d[i:]+d[:i]for i in range(len(d)))
def key(w):return canon(((w[-1]-w[0]-1)%K,)+tuple((a-b)%K for a,b in zip(w,w[1:])))
def rep(d):
 w=[0]
 for a in d[1:]:w.append((w[-1]-a)%K)
 assert (w[-1]-w[0]-1)%K==d[0]
 return tuple(w)
def arcs(d):
 # edit head in every twisted-necklace rotation; voltage = new head-old
 out=collections.defaultdict(set)
 n=len(d)
 for i in range(n):
  a=d[i:]+d[:i]
  for z in range(1,K):
   b=((a[0]-z)%K,(a[1]+z)%K)+a[2:]
   out[canon(b)].add(z)
 return out
def free(d):
 w=rep(d)
 for i in range(len(w)):
  v=set(w[i:]+tuple((x+1)%K for x in w[:i]))
  if any(a not in v and (a+1)%K not in v for a in range(K)):return False
 return True
def pads(d):return sorted({canon(d[:j]+(0,)+d[j:])for j in range(len(d))})
def lift(path):
 D=[[d for d in pads(x)if free(d)]for x in path]
 adj={d:arcs(d) for row in D for d in row}
 def rec(P):
  if len(P)==len(path):return P
  for d in D[len(P)]:
   if d in P:continue
   if P and len(adj[P[-1]].get(d,set()))<2:continue
   z=rec(P+[d])
   if z:return z
 return rec([])
import time
def find(n):
 st=time.perf_counter()
 # gaps between three equal markers; choose all a<=b<=c modulo cyclic reps
 starts=set()
 for a in range(n-3):
  for b in range(n-3-a):
   for c in range(n-3-a-b):
    d=n-4-a-b-c
    if a<=b and a<=c and a<=d:
     starts.add(canon((1,)+(0,)*a+(1,)+(0,)*b+(1,)+(0,)*c+(1,)+(0,)*d))
 from functools import lru_cache
 @lru_cache(None)
 def adj(d):
  return {e:zs for e,zs in arcs(d).items()if e!=d and len(zs)>=2 and free(e)}
 def dfs(P):
  if len(P)==5:return P
  for e in adj(P[-1]):
   if e not in P:
    v=dfs(P+[e])
    if v:return v
 for d in sorted(starts):
  if not free(d):continue
  p=dfs([d])
  if p:
   print(n,'found', [''.join(map(str,s))for s in p],[''.join(map(str,sorted(adj(x)[y])))for x,y in zip(p,p[1:])],round(time.perf_counter()-st,3),flush=True)
   return
 print(n,'none',len(starts),round(time.perf_counter()-st,3),flush=True)

for n in map(int,sys.argv[1:]):find(n)
