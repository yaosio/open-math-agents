"""Canonical compatible choice for sparse ordered marker-3 words.
This is a finite exact prototype, not yet an all-order theorem of
connectivity. Every assigned gap is coherent by definition.
Never use a private-conflicting or explicitly excluded orbit.
"""
from attach_exceptions import *
from weak_hub_test import good
from functools import lru_cache
from collections import Counter,deque
def U(w):
 # Sparse ordered marker orientation. Keep the extreme order even
 # when 0 or interior symbols are unique.
 return free(w) and w[0]==3 and 4 not in w and 0 in w and (3 not in w[1:]or len(w)-1-w[::-1].index(0)<w[1:].index(3)+1)
def Ucuts(w):
 # A cut that becomes an ordered U orientation has first a
 # in cut suffix, no a in prefix, no a+1 in suffix.
 N=len(w)
 for a in set(w):
  r=w.index(a)
  if (a+1)%5 in w[r:]:continue
  q=(3-a)%5;v=tuple((x+q)%5 for x in w[r:])+tuple((x+1+q)%5 for x in w[:r])
  if U(v):yield v
def pcuts(w):
 # A rare-head orientation must cut at the last occurrence of a,
 # and have no predecessor a-1 in its prefix. All translations.
 N=len(w)
 for a in set(w):
  r=N-1-w[::-1].index(a)
  if (a-1)%5 in w[:r]:continue
  v=w[r:]+tuple((x+1)%5 for x in w[:r])
  for q in range(5):
   u=tuple((x+q)%5 for x in v)
   W=word_source(u)
   if W is not None:yield u,W
def score(u):
 return (int(good(u)),sum(min(2,u.count(a))for a in (0,1,2)),min(u.count(0),2))
class Canon:
 def __init__(self,N,blocked=(),promoted=None):
  self.N=N;self.blocked=set(blocked);self.promoted=promoted or {}
 @lru_cache(maxsize=150000)
 def bykey(self,k):
  if k in self.blocked:return None
  w=rep(k);U0=list(Ucuts(w))
  if not U0:return None
  G={((sum(h)-self.N)%5)for h,W in pcuts(w)}
  if k in self.promoted:G.add(self.promoted[k])
  if len(G)>1:return None
  if G:U0=[u for u in U0 if (sum(u)-self.N)%5 in G]
  if not U0:return None
  b=max(map(score,U0));g=min((sum(u)-self.N)%5 for u in U0 if score(u)==b)
  return g,tuple(u for u in U0 if (sum(u)-self.N)%5==g)
 def allowed(self,w):
  x=self.bykey(key(w))
  if x is not None and x[0]==(sum(w)-self.N)%5:return x[1]
  return None
 def route(self,w,limit=40):
  # w is any free oriented word with its required gap.
  H=self.allowed(w)
  if H is None:return None
  q=deque((u,[u])for u in H);seen={key(u)for u in H};num=0
  while q and num<limit:
   u,P=q.popleft();num+=1
   if good(u):return P
   V=[]
   for i,x in enumerate(u):
    for y in range(5):
     if x==y:continue
     v=u[:i]+(y,)+u[i+1:];k=key(v)
     if k in seen:continue
     H2=self.allowed(v)
     if H2 is None:continue
     seen.add(k)
     for h in H2:V.append((h,P+[v,h]if v!=h else P+[h]))
   for z in sorted(V,key=lambda z:score(z[0]),reverse=True):q.append(z)
  return None
 def source(self,w,limit=100):
  # Normalize the source at the given phase; try all one-letter
  # edits, then look for coherent sparse-U path.
  starts=[]
  for i,x in enumerate(w):
   for y in range(5):
    if x==y:continue
    v=w[:i]+(y,)+w[i+1:];H=self.allowed(v)
    if H:starts.append((max(map(score,H)),v))
  starts.sort(reverse=True)
  if not starts:return None
  for _,v in starts[:10]:
   P=self.route(v,limit)
   if P:return [w,v]+P
  return None

def test():
 from random import Random
 R=Random(123);C=Counter()
 for N in (6,10,20):
  for _ in range(5000):
   w=tuple(R.randrange(5)for i in range(N))
   old={(v,word_source(v))for u in phases(w)if u[0]not in u[1:]for q in range(5)for v in [tuple((a+q)%5 for a in u)]if word_source(v)is not None}
   new=set(pcuts(w));assert old==new,(w,old,new)
   Uold={v for u in phases(w)for v in [tuple((a+3-u[0])%5 for a in u)]if U(v)}
   assert Uold==set(Ucuts(w)),(w,Uold,set(Ucuts(w)))
   C[N]+=1
 print('all cut reductions',C,flush=True)
if __name__=='__main__':test()
