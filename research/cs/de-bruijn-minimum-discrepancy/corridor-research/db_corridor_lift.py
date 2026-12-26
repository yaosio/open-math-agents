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
for raw in [
 ['0002224','0002244','0022044','0022042','0032042'],
 ['00002244','00022244','00022044','00220442','00320442'],
 ['000432','010432','010434','010134','013134']]:
 p=[key(tuple(map(int,w)))for w in raw]
 print('seed',len(p[0]),[''.join(map(str,d))for d in p],flush=True)
 for n in range(len(p[0])+1,31):
  q=lift(p)
  if not q:print('stalled',n,flush=True);break
  p=q
  print(n,[''.join(map(str,d))for d in p],[''.join(map(str,sorted(arcs(x)[y])))for x,y in zip(p,p[1:])],flush=True)
