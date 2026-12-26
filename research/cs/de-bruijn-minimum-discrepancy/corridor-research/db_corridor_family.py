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
def family(t):
 A=(0,)*(t+1)+(3,);B=(0,)*(t-1)+(3,)
 C=(0,)*(t-1)+(3,2,3);D=(0,)*(t-3)+(3,2,3);E=(0,)*(t-3)+(3,2,3,2,3)
 P=[canon(x)for x in (A+B+B,C+B+B,C+D+B,C+D+D,E+D+D)]
 return P
for t in range(3,101):
 P=family(t)
 e=[arcs(x).get(y,set())for x,y in zip(P,P[1:])]
 if len(set(P))!=5 or not all(map(free,P)) or any(len(d)<2 for d in e):
  print('fail',t,e,[free(d)for d in P]);break
 if t<8:print(t,3*t+2,[''.join(map(str,d))for d in P],e)
else:print('passed t=3..100')
