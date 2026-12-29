"""Exact two-external-word augmentation of two 99-code parents.
Perfect matching implies a 98-word subset of the union loses one slot:
either one common word, or one matched-pair choice. With a common word lost,
ordinary implication feasibility suffices. Otherwise remove a single
matched-pair vertex; it must separate all forced-left -> forced-right
paths. Intersect directed dominator sets to test all possible lost pairs
at once. Positive code checked directly; scoped pair-family exclusion only."""
from hole_code_recombine import F,D,bad,save
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
from pathlib import Path
import numpy as np,json,time,sys,itertools,functools
def bits(q):return sum(1<<int(i) for i in np.flatnonzero(q))
def els(q):
 while q:
  v=q&-q;q-=v;yield v.bit_length()-1
def aug(A,B):
 common=sorted(A&B);L=sorted(A-set(common));R=sorted(B-set(common));n=len(L);assert n==len(R)
 if not n:return (0,0,0)
 G=bad[np.ix_(L,R)];match=maximum_bipartite_matching(csr_matrix(G),perm_type='column')
 if np.any(match<0):
  from hole_code_recombine import recombine
  recombine(A,B,False);raise AssertionError('would have found witness')
 R=[R[j] for j in match];G=G[:,match];allmask=(1<<n)-1
 adj=[bits(row) for row in G];pred=[bits(row) for row in G.T]
 reach=adj.copy()
 for k in range(n):
  for j in range(n):
   if reach[j]>>k&1:reach[j]|=reach[k]
 @functools.lru_cache(None)
 def dominators(u):
  reachable=reach[u];dom=[0]*n
  for v in els(reachable):dom[v]=1<<u if v==u else reachable
  change=True
  while change:
   change=False
   for v in els(reachable&~(1<<u)):
    z=reachable
    for j in els(pred[v]&reachable&~(1<<v)):z&=dom[j]
    z|=1<<v
    if z!=dom[v]:dom[v]=z;change=True
  return dom
 def closure(T,active=allmask):
  seen=T&active;pending=seen
  while pending:
   a=pending&-pending;pending-=a;u=a.bit_length()-1;new=adj[u]&active&~seen;seen|=new;pending|=new
  return seen
 allowed=np.ones(len(F),dtype=bool);allowed[list(A|B)]=False
 comm=bad[:,common];allowed&=comm.sum(axis=1)<=1;V=np.flatnonzero(allowed)
 if len(V)<2:return (0,0,0)
 cb=comm[V];ci=[int(np.argmax(q)) if q.any() else -1 for q in cb]
 T=[bits(q) for q in bad[np.ix_(V,R)]];Z=[bits(q) for q in bad[np.ix_(V,L)]]
 x,y=np.nonzero(np.triu(D[np.ix_(V,V)]>=3,1));eligible=len(x);prefilter=0;tested=0
 for i,j in zip(x,y):
  a,b=ci[i],ci[j]
  if a>=0 and b>=0 and a!=b:continue
  c=a if a>=0 else b
  t=T[i]|T[j];z=Z[i]|Z[j];both=t&z
  if both.bit_count()>(0 if c>=0 else 1):continue
  prefilter+=1;drop=-1
  if c>=0:
   cl=0
   for u in els(t):cl|=reach[u]
   if cl&z:continue
   active=allmask
  else:
   possible=allmask
   for u in els(t):
    hit=reach[u]&z
    if not hit:continue
    dom=dominators(u)
    for v in els(hit):
     possible&=dom[v]
     if not possible:break
    if not possible:break
   if not possible:continue
   drop=(possible&-possible).bit_length()-1;active=allmask^(1<<drop);cl=closure(t,active)
   assert not cl&z&active
  tested+=1
  Q={w for k,w in enumerate(common) if k!=c}
  for k in els(active):Q.add(L[k] if cl>>k&1 else R[k])
  Q|={int(V[i]),int(V[j])};assert len(Q)==100;save(Q)
 return eligible,prefilter,tested
if __name__=='__main__':
 P=[frozenset(w) for w in json.load(open('/tmp/a373-recombined-99-codes.json'))][:int(sys.argv[1])]
 counts=[0,0,0];tested=0;t=time.monotonic();threshold=int(sys.argv[2])
 for i,j in itertools.combinations(range(len(P)),2):
  if len(P[i]&P[j])<threshold:continue
  q=aug(P[i],P[j]);counts=[a+b for a,b in zip(counts,q)];tested+=1
  if tested%50==0:print('parent pairs',tested,'compatible extra pairs',counts[0],'after quick cuts',counts[1],'elapsed',time.monotonic()-t,flush=True)
 print('complete',tested,'counts',counts,'overlap threshold',threshold,'elapsed',time.monotonic()-t,flush=True)
