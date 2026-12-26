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
 cut=len(T)
 if I in S and I+3 in S:
  if cnt[I]==1 or qmark==I%5:cut=len(T)-T[::-1].index(I)
  else:cut=T.index(I+3)
 assert A in J
 blocks=[];prev=0
 # Marked positions are excluded. Also split at extreme cut.
 for j in sorted(fixed|{cut,len(T)}):
  if prev<j:blocks.append((prev,j))
  prev=j+int(j in fixed)
 # If cut was not a fixed position, the block after it starts at cut.
 # In case fixed position coincides with cut, exclude it just once.
 last=V;yield V
 if threshold is not None and support(V)<=threshold:return
 for l,r in blocks:
  allowed=K-{I+3} if cut<len(T) and r<=cut else K-{I} if cut<len(T) else K
  assert all(x in allowed for x in T[l:r])
  # Insertion sort with fixed marks and cut; each adjacent swap is
  # a small exact path using the compensating hidden head.
  for i in range(l+1,r):
   j=i
   while j>l and T[j-1]>T[j]:
    x,y=T[j-1],T[j];P=swap(A,x,y,J,allowed)
    assert P is not None,(V,b,I,A,x,y,J,allowed)
    assert P[0]==(x,y) and P[-1]==(y,x)
    for p,q in P[1:]:
     T[j-1]=p;T[j]=q
     W=(A+x+y-p-q,)+tuple(T)
     if verify:
      nz=check(W,b,I)
      assert sum(a!=d for a,d in zip(W[1:],last[1:]))==1
      assert (sum(W)-N)==0
     else:nz=support(W)
     yield W;last=W
     if threshold is not None and nz<=threshold:
      assert nz>=threshold-3,('crossing bound',nz)
      return
    j-=1
  assert T[l:r]==sorted(T[l:r])
 if threshold is not None:raise AssertionError(('sorted without crossing',support(last),V,b,fixed,blocks))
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
