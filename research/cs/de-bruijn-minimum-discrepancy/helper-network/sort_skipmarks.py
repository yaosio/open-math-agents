"""Construct exact voltage-compatible paths from rich normalized rare
helpers to support <=14. Uses the finite local swap audit. Ordinary
all-order argument is in README; finite tests validate actual paths.
"""
from mean_helper_graph import key,deltas,free
from swap_audit import swap
from collections import Counter
from random import Random
from time import monotonic
import sys
def normalize(w):
 N=len(w);r=(-sum(w))%N
 u=w[r:]+tuple(x+1 for x in w[:r]);m=sum(u)//N
 return tuple(a+1-m for a in u)
def support(V):return sum(x!=0 for x in deltas(tuple(a%5 for a in V)))
def check(V,b,I):
 N=len(V);assert sum(V)==N and min(V)>=I and max(V)<=I+3
 if I in V and I+3 in V:assert V.index(I+3)>N-1-V[::-1].index(I)
 h=(b,)+tuple(a%5 for a in V[1:])
 assert b not in h[1:] and free(h) and not free(tuple(a%5 for a in V))
 return support(V)
def path(V,b,verify=True,threshold=14):
 """Yields normalized sources for each single-coordinate helper edit.
 Stop at first support <=14. Head is hidden; helper head b stays fixed."""
 V=tuple(V);N=len(V);I=-1 if min(V)<0 else 0
 A=V[0];T=list(V[1:]);S=set(T);cnt=Counter(T);fixed={i for i,x in enumerate(T)if cnt[x]==1}
 H=(b,)+tuple(x%5 for x in T)
 assert free(H) and b not in H[1:]
 pmark=qmark=None
 for c in range(5):
  if c in H:continue
  p,q=(c-1)%5,(c+1)%5
  if p==b:continue # head is automatically earlier than present q
  i=next(i for i,x in enumerate(T)if x%5==p)
  j=len(T)-1-next(i for i,x in enumerate(reversed(T))if x%5==q)
  assert i<j;fixed.update((i,j));pmark=p;qmark=q
 J=frozenset(x for x in range(I,I+4)if x%5!=b and not(x==I+3 and I in S))
 K=frozenset(x for x in range(I,I+4)if x%5!=b and not((x==I or x==I+3)and x not in S))
 assert A in J
 positions=[i for i in range(len(T))if i not in fixed]
 last=V;yield V
 if threshold is not None and support(V)<=threshold:return
 # Sort all unmarked positions as one subsequence, even across marks.
 # If the inverted pair contains an extreme, actual original order
 # ensures the intervening marked letters cannot be the other extreme.
 for i in range(1,len(positions)):
  j=i
  while j>0 and T[positions[j-1]]>T[positions[j]]:
   a0,a1=positions[j-1],positions[j];x,y=T[a0],T[a1]
   assert not(x==I+3 and y==I)
   allowed=frozenset(a for a in range(I,I+4)if a%5!=b and not((a==I or a==I+3)and a not in (x,y)))
   P=swap(A,x,y,J,allowed);assert P is not None
   for p,q in P[1:]:
    T[a0]=p;T[a1]=q;W=(A+x+y-p-q,)+tuple(T)
    nz=check(W,b,I)if verify else support(W)
    assert sum(a!=d for a,d in zip(W[1:],last[1:]))==1
    yield W;last=W
    if threshold is not None and nz<=threshold:return
   j-=1
 assert [T[i]for i in positions]==sorted(T[i]for i in positions)
 if threshold is not None:raise AssertionError(('sorted without crossing',support(last),V,b,fixed,positions))
def go(N,tries,seed):
 R=Random(seed);T=monotonic();total=0;largest=0;starts=Counter();roots=Counter();no=0;dense=0
 for _ in range(tries):
  w=tuple(R.randrange(3)for _ in range(N));V=normalize(w);v=tuple(a%5 for a in V);s=support(V)
  if s<=14:continue
  dense+=1
  B=[b for b in range(5)if b not in v[1:]and free((b,)+v[1:])]
  assert len(B)==1,(V,B)
  b=B[0];cnt=0
  for W in path(V,b):last=W;cnt+=1
  steps=cnt-1;total+=steps;largest=max(largest,steps);starts[b]+=1;roots[support(last)]+=1
 print(N,'samples',tries,'dense',dense,'all reach root',sum(roots.values()),'root supports',dict(roots),'markers',dict(starts),'total edits',total,'max edits',largest,'sec',round(monotonic()-T,3),flush=True)
if __name__=='__main__':
 for N in map(int,sys.argv[1:]):go(N,300 if N<=100 else 30,12345+N)
