"""Exact classification of 15-step geodesic state paths on four bits.
Every state occurs, so forbidding every direct forward shortcut is
necessary and sufficient if all consecutive edges remain enabled.
No assertion about number of different syntactic rule sets."""
from collections import Counter
import itertools
n=4;N=16;T=[sum(1<<p for p in range(8)if(u>>(p//2)&1)==p%2)for u in range(N)]
P=[]
def allowed(q):
 a=[255^(1<<e)for e in range(8)]
 for i,u in enumerate(q):
  for v in q[i+2:]:
   d=u^v
   if d and d&(d-1)==0:
    k=d.bit_length()-1;a[2*k+(v>>k&1)]&=~T[u]
 for u,v in zip(q,q[1:]):
  k=(u^v).bit_length()-1
  if not(a[2*k+(v>>k&1)]&T[u]):return None
 return a
def dfs(q,seen):
 if len(q)==16:
  if allowed(q) is not None:P.append(tuple(q))
  return
 for i in range(4):
  v=q[-1]^(1<<i)
  if not(seen>>v&1):dfs(q+[v],seen|1<<v)
dfs([0],1)
def canon(q,rev=False):
 choices=[q]
 if rev:choices.append(tuple(x^q[-1]for x in q[::-1]))
 return min(tuple(sum((x>>i&1)<<p[i]for i in range(4))for x in z)for z in choices for p in itertools.permutations(range(4)))
C=Counter(canon(q)for q in P);R=Counter(canon(q,True)for q in P)
print('Hamiltonian feasible paths',len(P),'goal weights',Counter(q[-1].bit_count()for q in P),'perm classes',len(C),'reversal classes',len(R))
for q,k in R.items():print(k,'end',q[-1],'flips',''.join(str((u^v).bit_length())for u,v in zip(q,q[1:])))
assert len(P)==96 and len(C)==4 and len(R)==3
from collections import deque
for q in P:
 a=allowed(q);D={0:0};todo=deque([0])
 while todo:
  u=todo.popleft()
  for i in range(4):
   v=u^(1<<i);e=2*i+(v>>i&1)
   if (a[e]&T[u]) and v not in D:D[v]=D[u]+1;todo.append(v)
 assert D[q[-1]]==15
print('All 96 maximal permissible guard graphs independently BFS-verified: distance15')
