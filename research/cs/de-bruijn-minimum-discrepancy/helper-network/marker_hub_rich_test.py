"""Test constructive rich-family paths; generic proof in marker_hub_theorem.md."""
from attach_exceptions import word_source, key
from sort_global import path
from random import Random
from collections import Counter
from time import monotonic
def to_hub3(V):
 T=list(V[1:]);A=V[0];n=len(V);out=[(3,)+tuple(a%5 for a in T)]
 while -1 in T:
  if A==-1:
   i=T.index(2);T[i]=1;A+=1;out.append((3,)+tuple(a%5 for a in T))
   assert T.count(2)>=2
   assert word_source(out[-1])==(A,)+tuple(T)
  i=T.index(-1);T[i]=0;A-=1;out.append((3,)+tuple(a%5 for a in T))
  assert word_source(out[-1])==(A,)+tuple(T)
 return out
def go(n,tries=5000):
 R=Random(n+43);C=Counter();st=monotonic()
 for _ in range(tries):
  T=tuple(R.choice([-1,0,1,2])for _ in range(n-1));w=(3,)+tuple(a%5 for a in T)
  W=word_source(w)
  if W is not None and all(T.count(a)>=2 for a in (0,1,2)):
   H=to_hub3(W);assert len(H)<=2*n+1 and 4 not in H[-1]
   assert all(sum(a!=b for a,b in zip(u,v))==1 for u,v in zip(H,H[1:]))
   C['marker3']+=1;C['marker3 edits']+=len(H)-1
  T=tuple(R.randrange(4)for _ in range(n-1));w=(4,)+T
  W=word_source(w)
  if W is not None and all(T.count(a)>=3 for a in range(4)):
   H=list(path(W,4,threshold=None));assert all(all(V[1:].count(a)>=2 for a in range(4))for V in H)
   assert H[-1][1:]==tuple(sorted(T))
   C['marker4']+=1;C['marker4 sorting edits']+=len(H)-1
 print(n,C,'sec',round(monotonic()-st,3),flush=True)
if __name__=='__main__':
 for n in (20,30,50,100):go(n)
