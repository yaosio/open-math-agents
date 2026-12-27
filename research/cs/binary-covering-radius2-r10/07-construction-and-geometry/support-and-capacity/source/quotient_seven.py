"""Exact affine support classes for 7 nonempty fibers over F2^4.
Enumerate numerical fiber profiles of A50 satisfying necessary syndrome pair capacities.
"""
from itertools import combinations,permutations
from collections import Counter
from functools import lru_cache
from time import monotonic
D=tuple(range(16));basis=(0,1,2,4,8)
@lru_cache(None)
def trans(S):
 # all affine-basis normalizations of S, unique canonical mask
 b=[]
 for o in S:
  x=[v^o for v in S if v!=o]
  for p in permutations(x,4):
   span=[0];ok=True
   for v in p:
    if v in span:ok=False;break
    span += [a^v for a in span]
   if not ok:continue
   inv={v:i for i,v in enumerate(span)}
   b.append(tuple(sorted(inv[v^o]for v in S)))
 return min(b)
def classes():
 out=set()
 for c in combinations([v for v in D if v not in basis],2):
  S=tuple(sorted(basis+c))
  out.add(trans(S))
 return sorted(out)

def profiles(S):
 n=len(S);pairs=[[]for _ in D]
 for i,j in combinations(range(n),2):pairs[S[i]^S[j]].append((i,j))
 if any(not pairs[d]for d in range(1,16)):return [],0,[]
 unique=[z[0]for z in pairs[1:]if len(z)==1];deg=Counter(i for p in unique for i in p)
 order=sorted(range(n),key=lambda i:-deg[i]);pos=[0]*n;cnt=0;good=[]
 def rec(k,remaining):
  nonlocal cnt
  if k==n:
   if remaining:return
   cnt+=1
   if sum(x*(x-1)//2 for x in pos)<63:return
   if any(sum(pos[i]*pos[j]for i,j in P)<64 for P in pairs[1:]):return
   good.append(tuple(pos));return
  i=order[k];rest=order[k+1:]
  # each connected unique neighbor that is already assigned sets minimum for i
  lo=max([1]+[(64+pos[j]-1)//pos[j]for a,b in unique for j in ([a]if b==i else [b]if a==i else [])if pos[j]])
  for x in range(lo,remaining-len(rest)+1):
   pos[i]=x
   # lower bound on unassigned variables from assigned neighbors, and independent edges.
   lb={v:1 for v in rest}
   for a,b in unique:
    if a in lb and pos[b]:lb[a]=max(lb[a],(64+pos[b]-1)//pos[b])
    if b in lb and pos[a]:lb[b]=max(lb[b],(64+pos[a]-1)//pos[a])
   if x+sum(lb.values())>remaining:continue
   # disjoint unique-edge lower bounds for remaining variables
   E=[(a,b)for a,b in unique if a in lb and b in lb];used=set();extra=0
   for a,b in E:
    if a not in used and b not in used:
     extra+=max(0,16-lb[a]-lb[b]);used.update((a,b))
   if x+sum(lb.values())+extra>remaining:continue
   rec(k+1,remaining-x)
  pos[i]=0
 rec(0,50);return good,cnt,unique
if __name__=='__main__':
 t=monotonic();C=classes();print('classes',len(C),'time',monotonic()-t,flush=True)
 for S in C:
  G,n,U=profiles(S);print(S,'unique',len(U),'leaves',n,'profiles',len(G),'samples',G[:12],flush=True)
