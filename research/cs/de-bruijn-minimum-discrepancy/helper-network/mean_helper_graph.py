"""Exact small-order census of oriented mean-one rare helper graph.
For unambiguous dense repairs, color is anchor + sum(helper)-N mod5.
A one-letter edit between oriented words respects this color.
"""
import itertools,sys,time
from collections import defaultdict,Counter,deque
from functools import lru_cache
def canon(d):
 n=len(d);D=d+d;i=0;j=1;k=0
 while i<n and j<n and k<n:
  a,b=D[i+k],D[j+k]
  if a==b:k+=1;continue
  if a>b:
   i+=k+1
   if i==j:i+=1
  else:
   j+=k+1
   if j==i:j+=1
  k=0
 return D[min(i,j):min(i,j)+n]
def deltas(w):return ((w[-1]-w[0]-1)%5,)+tuple((a-b)%5 for a,b in zip(w,w[1:]))
def key(w):return canon(deltas(w))
def free(w):
 seen=0;wit=0
 for a in w:
  if seen>>((a-2)%5)&1:wit|=1<<((a-1)%5)
  seen|=1<<a
 return seen|wit==31
def census(N):
 t=time.monotonic();P=[5**i for i in range(N)]
 def code(w):return sum(a*p for a,p in zip(w,P))
 normseen=set();byorbit={};data={};ambiguous=set();nosrc=set()
 for w in itertools.product(range(3),repeat=N):
  r=(-sum(w))%N
  s=w[r:]+tuple(x+1 for x in w[:r]);mean=sum(s)//N
  v=tuple((a+1-mean)%5 for a in s);z=code(v)
  if z in normseen:continue
  normseen.add(z);assert not free(v)
  sk=key(v);support=sum(x!=0 for x in sk);found=False
  for b in set(range(5))-set(v[1:]):
   h=(b,)+v[1:]
   if not free(h):continue
   found=True;u=code(h);hk=key(h)
   if hk in byorbit and byorbit[hk]!=u:
    ambiguous.add(byorbit[hk]);ambiguous.add(u)
   else:byorbit[hk]=u
   if u in data:assert data[u][0]==sk and data[u][1]==support
   data[u]=sk,support,h,v
  if not found:nosrc.add(sk)
 for u in ambiguous:
  assert data[u][1]<=10
  del data[u]
 print('order',N,'private oriented repairs',len(data),'ambiguous phases',len(ambiguous),'dense',sum(s>10 for _,s,_,_ in data.values()),'no-head candidates',len(nosrc),'gen sec',round(time.monotonic()-t,3),flush=True)
 # Family includes only unambiguous repair orbits; each has consistent
 # depth, so connected components represent valid color-compatible
 # trees before the separate sparse core issue.
 dense={u for u,(_,s,_,_)in data.items()if s>10}
 sparse=set(data)-dense
 def nei(u):
  h=data[u][2]
  for a,p in zip(h,P):
   for v in range(5):
    if v!=a:
     c=u+(v-a)*p
     if c in data:yield c
 seen=set(sparse);Q=deque(sparse)
 # Reverse nonincreasing-support reach: include dense predecessor if
 # it can reach lower (or equal) support at the reached vertex.
 while Q:
  u=Q.popleft();s=data[u][1]
  for v in nei(u):
   if v not in seen and data[v][1]>=s:
    seen.add(v);Q.append(v)
 rem=dense-seen;immediate=sum(any(data[v][1]<data[u][1]for v in nei(u))for u in dense)
 print('monotone reach',len(dense)-len(rem),'immediate decrease',immediate,'unreached',len(rem),'secs',round(time.monotonic()-t,3),flush=True)
 left=set(data);hist=Counter();rootless=[];maxcomp=0
 while left:
  root=left.pop();Q=deque([root]);n=1;nd=int(root in dense);nsp=1-nd
  while Q:
   u=Q.popleft()
   for v in nei(u):
    if v not in left:continue
    left.remove(v);Q.append(v);n+=1
    if v in dense:nd+=1
    else:nsp+=1
  hist[(bool(nd),bool(nsp))]+=1;maxcomp=max(maxcomp,n)
  if nd and not nsp:rootless.append((root,n,nd))
 print('components',sum(hist.values()),'hist',hist,'maxcomp',maxcomp,'rootless dense',len(rootless),'rootless vertices',sum(r[2]for r in rootless),'sec',round(time.monotonic()-t,3),flush=True)
 if rem:
  print('unreached examples',[(''.join(map(str,data[u][3])),''.join(map(str,data[u][2])),data[u][1])for u in sorted(rem)[:10]],flush=True)
if __name__=='__main__':
 for N in map(int,sys.argv[1:]):census(N)
