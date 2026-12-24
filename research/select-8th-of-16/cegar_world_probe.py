"""Counterexample-guided adversarial order subset.
Find a decision tree correct on a finite subset, then add actual orders on
which that tree fails. A NO on the subset is a valid original lower bound;
a YES is *only* for the subset. Ordinary exploratory solver."""
import time,collections,json,gzip
from restricted_world_probe import sample,stream_items
from projection_bound import below,bits,add
from itertools import combinations
from functools import lru_cache

def CEGAR(P,k,b,steps=12,limit=150000):
 n=len(P);full=(1<<n)-1;A=set(sample(P,k,2));t0=time.monotonic()
 def topo(Q,S):
  B=below(Q);out=[]
  while S:
   i=next(i for i in bits(S)if not B[i]&S);out.append(i);S^=1<<i
  return tuple(out)
 def bad(Q,e):
  B=below(Q)
  if B[e].bit_count()<k-1:
   return topo(Q,B[e])+(e,)+topo(Q,full^(B[e]|1<<e))
  if Q[e].bit_count()<n-k:
   return topo(Q,full^(Q[e]|1<<e))+(e,)+topo(Q,Q[e])
  return None
 for step in range(steps):
  A0=sorted(A);N=len(A0);out=[0]*n;queries=[]
  for i,x in enumerate(A0):out[x[k-1]]|=1<<i
  for x,y in combinations(range(n),2):
   if P[x]>>y&1 or P[y]>>x&1:continue
   M=sum(1<<i for i,W in enumerate(A0)if W.index(x)<W.index(y))
   queries.append((x,y,M))
  nc=0;strategy={}
  @lru_cache(None)
  def refute(S,d):
   nonlocal nc
   nc+=1
   if nc>limit:raise TimeoutError
   labels=[i for i,O in enumerate(out)if S&O]
   if len(labels)<=1:
    strategy[S,d]=('leaf',labels[0] if labels else 0)
    return False
   if len(labels)>1<<d or d==0:return True
   qs=[];seen=set()
   for x,y,M in queries:
    a=S&M;c=S^a
    if not a or not c:continue
    aa=min(a,c)
    if aa in seen:continue
    seen.add(aa);qs.append((max(a.bit_count(),c.bit_count()),x,y,a,c))
   for _,x,y,a,c in sorted(qs):
    if c.bit_count()>a.bit_count():first,second=c,a
    else:first,second=a,c
    if refute(first,d-1)or refute(second,d-1):continue
    strategy[S,d]=('cmp',x,y,a,c)
    return False
   return True
  S=(1<<N)-1
  try:no=refute(S,b)
  except TimeoutError:print('UNKNOWN',step,N,nc,round(time.monotonic()-t0,2),flush=True);return
  if no:print('NO',step,N,nc,round(time.monotonic()-t0,2),flush=True);return
  extra=set();visits=0
  def walk(Q,S,d):
   nonlocal visits
   if len(extra)>=256:return
   visits+=1;tag,*w=strategy[S,d]
   if tag=='leaf':
    X=bad(Q,w[0])
    if X is not None:
     assert X[k-1]!=w[0] and X not in A
     extra.add(X)
    return
   x,y,a,c=w
   if not (Q[y]>>x&1):walk(Q if Q[x]>>y&1 else add(Q,x,y),a,d-1)
   if not (Q[x]>>y&1):walk(Q if Q[y]>>x&1 else add(Q,y,x),c,d-1)
  walk(P,S,b)
  print('step',step,'orders',N,'minimax nodes',nc,'new counterexamples',len(extra),'tree visits',visits,'seconds',round(time.monotonic()-t0,2),flush=True)
  if not extra:print('FULL UPPER FOUND - contradiction requires audit',flush=True);return
  A|=extra
if __name__=='__main__':
 c=collections.Counter()
 for mode,obj in stream_items('root-exact-cover.json.gz'):
  if mode!='node':continue
  sid,i,r=obj;P=tuple(r['P']);k=r['k'];b=r['b'];key=len(P),k,b
  if key not in [(12,6,9),(12,6,10),(15,8,13),(11,6,8)]or c[key]:continue
  c[key]+=1;print('CASE',key,sid,i,flush=True);CEGAR(P,k,b)
  if len(c)==4:break
