"""Explore a strictly weaker selection game on selected total orders.
A NO in this game implies a valid lower bound on the original poset.
A YES or timeout says nothing about the original. No numeric oracle.
"""
import sys,collections,random,time,json,gzip
from projection_bound import below,bits
from itertools import combinations
from functools import lru_cache
s=open('verify_grouped_graph.py').read()
exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])

def sample(P,k,rounds):
 n=len(P);B=below(P);full=(1<<n)-1;rng=random.Random(17);worlds=[]
 def topo(S,order):
  out=[]
  while S:
   x=min((x for x in bits(S)if not B[x]&S),key=lambda i:order[i])
   out.append(x);S^=1<<x
  return tuple(out)
 for L0 in combinations(range(n),k-1):
  L=sum(1<<i for i in L0)
  if any(B[i]&~L for i in L0):continue
  U=full^L
  for e in bits(U):
   if B[e]&U:continue
   R=U^(1<<e)
   for j in range(rounds):
    pri=list(range(n))
    if j==1:pri.reverse()
    elif j>1:rng.shuffle(pri)
    worlds.append(topo(L,pri)+(e,)+topo(R,pri))
 return list(set(worlds))

def test(P,k,b,rounds,limit):
 A=sample(P,k,rounds);n=len(P);N=len(A);out=[0]*n;queries=[]
 for i,x in enumerate(A):out[x[k-1]]|=1<<i
 for x,y in combinations(range(n),2):
  if P[x]>>y&1 or P[y]>>x&1:continue
  M=0
  for i,W in enumerate(A):
   if W.index(x)<W.index(y):M|=1<<i
  queries.append(M)
 queries=list(set(queries));nc=0;t=time.monotonic()
 @lru_cache(None)
 def go(S,d):
  nonlocal nc
  nc+=1
  if nc>limit:raise TimeoutError
  num=sum(bool(S&O)for O in out)
  if num<=1:return False # exists a leaf tree
  if num>1<<d:return True
  if d==0:return True
  qs=[];seen=set()
  for M in queries:
   a=S&M;c=S^a
   if not a or not c:continue
   if a>c:a,c=c,a
   if a in seen:continue
   seen.add(a)
   qs.append((max(a.bit_count(),c.bit_count()),a,c))
  for _,a,c in sorted(qs):
   if go(c,d-1):continue
   if go(a,d-1):continue
   return False
  return True
 try:verdict='NO' if go((1<<N)-1,b) else 'YES'
 except TimeoutError:verdict='UNKNOWN'
 return N,len(queries),verdict,nc,round(time.monotonic()-t,3)

if __name__=='__main__':
 seen=collections.Counter()
 for mode,obj in stream_items('root-exact-cover.json.gz'):
  if mode!='node':continue
  _,_,r=obj;P=tuple(r['P']);k=r['k'];b=r['b'];n=len(P);key=n,k,b
  if key not in [(12,6,9),(12,6,10),(15,8,13),(11,6,8),(9,5,7)]:continue
  if seen[key]>=4:continue
  seen[key]+=1
  for rounds in (2,5,10):
   R=test(P,k,b,rounds,50000);print(key,seen[key],rounds,R,flush=True)
   if R[2]=='NO':break
  if sum(seen.values())==20:break
