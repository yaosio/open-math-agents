"""Monotone symmetry transfer: if known P embeds into stronger Q on
the same number of elements, V(P)>=V(Q). An outcome-independent
opening for Q costing t gives V(P)>=V_antichain-t. Search embeddings
only in small audited symmetric-opening lists. One-way relations,
not isomorphism. Verify explicit permutation.
"""
from projection_bound import below,bits,induced,reduce,add,TABLE
from fast_projection import SYM,cuts,known
from probe_runnerup import runner
from itertools import combinations
from functools import lru_cache
import time,collections

def embed(P,Q):
 n=len(P);B=below(P);C=below(Q);full=(1<<n)-1
 cand=[sum(1<<j for j in range(n) if P[i].bit_count()<=Q[j].bit_count() and B[i].bit_count()<=C[j].bit_count()) for i in range(n)]
 M=[None]*n
 def rec(left,c):
  if not left:return True
  union=0
  for i in bits(left):union|=c[i]
  if union.bit_count()<left.bit_count():return False
  i=min(bits(left),key=lambda x:(c[x].bit_count(),-(P[x]|B[x]).bit_count()))
  rem=left^(1<<i)
  for j in bits(c[i]):
   new=c.copy();ok=True
   for x in bits(rem):
    v=c[x]&~(1<<j)
    if P[i]>>x&1:v&=Q[j]
    if B[i]>>x&1:v&=C[j]
    if not v:ok=False;break
    new[x]=v
   if ok:
    M[i]=j
    if rec(rem,new):return True
    M[i]=None
  return False
 if rec(full,cand):
  assert sorted(M)==list(range(n))
  assert all(Q[M[i]]>>M[j]&1 for i in range(n) for j in bits(P[i]))
  return M
 return None

ROWS={n:sorted((P,t,path) for b in O.buckets.values() for P,t,path in b) for n,O in SYM.items()}
for n in ROWS:ROWS[n].sort(key=lambda a:a[1])

@lru_cache(maxsize=100000)
def complete(P,k,need):
 P,k=reduce(P,k);n=len(P)
 if n not in ROWS:return None
 base=TABLE[n][min(k,n+1-k)-1];tmax=base-need
 edge=sum(x.bit_count() for x in P)
 for Q,t,path in ROWS[n]:
  if t>tmax:break
  if sum(x.bit_count() for x in Q)<edge:continue
  m=embed(P,Q)
  if m is not None:return base-t,Q,t,path,m
 return None

def refute(P,k,budget,M=4):
 P,k=reduce(P,k);n=len(P)
 v=known(P,k,True)
 if v is not None and v>budget:return ('known',v)
 w=complete(P,k,budget+1)
 if w:return ('completion',w)
 for D,U,S,k2,c in cuts(P,k,M):
  if TABLE[S.bit_count()][min(k2,S.bit_count()+1-k2)-1]+c<=budget:continue
  Q=induced(P,S)
  v=known(Q,k2,True)
  if v is not None and v+c>budget:return ('projection',D,U,k2,c,v)
  if len(reduce(Q,k2)[0])<=12:continue
  w=complete(Q,k2,budget-c+1)
  if w:return ('projected completion',D,U,k2,c,w)
 return None

if __name__=='__main__':
 for chain in (False,True):
  P,k=reduce(runner(chain),8);t=time.time()
  print('chain',chain,'root',refute(P,k,13),flush=True)
  count=collections.Counter();surv=[];B=below(P)
  for x,y in combinations(range(len(P)),2):
   if (P[x]|B[x])>>y&1:continue
   a=refute(add(P,x,y),k,12)
   if a is None:a=refute(add(P,y,x),k,12)
   if a:
    count[a[0]]+=1
    if 'completion' in a[0]:print('new',x,y,a,flush=True)
   else:surv.append((x,y))
  print('survive',len(surv),'counts',dict(count),'seconds',time.time()-t,flush=True)
