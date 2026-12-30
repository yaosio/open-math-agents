"""Exact small-slice clique capacities, independent of SAT encoding."""
from pathlib import Path
import sys,itertools,time
p=Path('../scratch-cache')
def load(k):
 z=list(map(int,(p/f'order12-hardpool{k}.txt').read_text().split()));W=z[1:];assert z[0]==len(W)==len(set(W))
 C=list(map(int,(p/f'order12-hardcore{k}.txt').read_text().split()))
 D=lambda x:tuple(x//3**i%3 for i in range(7))
 W0=list(map(D,W));C0=list(map(D,C))
 def hd(x,y):return sum(a!=b for a,b in zip(x,y))
 assert all(hd(x,y)>=3 for x,y in itertools.combinations(C0,2))
 complete={x for x in range(2187) if all(hd(D(x),y)>=3 for y in C0)}
 assert complete==set(W)
 A=[sum(1<<j for j,y in enumerate(W0) if hd(x,y)>=3) for x in W0]
 nodes=0;deadline=time.monotonic()+90
 def maxcl(P):
  best=0
  def rec(P,d):
   nonlocal best,nodes
   nodes+=1
   if nodes%1024==0 and time.monotonic()>deadline:raise TimeoutError
   if d+P.bit_count()<=best:return
   vs=[];ns=[];c=0;Q=P
   while Q:
    c+=1;Z=Q
    while Z:
     i=(Z&-Z).bit_length()-1;b=1<<i;vs.append(i);ns.append(c);Q^=b;Z&=~(b|A[i])
   for i,k in zip(vs[::-1],ns[::-1]):
    if d+k<=best:return
    R=P&A[i]
    if R:rec(R,d+1)
    else:best=max(best,d+1)
    P^=1<<i
  rec(P,0);return best
 def anchors(P,t,path=0):
  nonlocal nodes
  nodes+=1
  if nodes%1024==0 and time.monotonic()>deadline:raise TimeoutError
  if t==0:
   yield path,P;return
  if P.bit_count()<t:return
  vs=[];ns=[];c=0;Q=P
  while Q:
   c+=1;Z=Q
   while Z:
    i=(Z&-Z).bit_length()-1;b=1<<i;vs.append(i);ns.append(c);Q^=b;Z&=~(b|A[i])
  for i,k in zip(vs[::-1],ns[::-1]):
   if k<t:return
   yield from anchors(P&A[i],t-1,path|(1<<i))
   P^=1<<i
 # Entire pool is g-invariant. Cache exact residuals up to the group.
 perms=list(itertools.permutations(range(3)));pi=[3,4,2,1,0,5,6];si=[5,5,4,2,2,3,0]
 def g(v):
  d=[v//3**i%3 for i in range(6,-1,-1)];b=[0]*7
  for j in range(7):b[pi[j]]=perms[si[j]][d[j]]
  return sum(b[j]*3**(6-j) for j in range(7))
 I={v:i for i,v in enumerate(W)}
 G=[I[g(w)] for w in W];assert len(set(G))==len(W)
 def gm(m):
  n=0
  while m:
   z=m&-m;m^=z;n|=1<<G[z.bit_length()-1]
  return n
 def canon(m):
  q=m;best=m
  for _ in range(11):q=gm(q);best=min(q,best)
  return best
 joint_cache={};joint_calls=0
 def recover(P,n,path=0):
  if n<=0:return path
  if P.bit_count()<n:return None
  vs=[];bs=[];c=0;Q=P
  while Q:
   c+=1;Z=Q
   while Z:
    i=(Z&-Z).bit_length()-1;b=1<<i;vs.append(i);bs.append(c);Q^=b;Z&=~(b|A[i])
  for i,b in zip(vs[::-1],bs[::-1]):
   if b<n:return None
   r=recover(P&A[i],n-1,path|(1<<i))
   if r is not None:return r
   P^=1<<i
  return None
 def nested(groups,caps,need):
  # If sum(t_i-1)<need, at least one slice contains a t_i anchor.
  # Spread any slack reduction among t's; never force a stronger property.
  t=list(caps);slack=sum(t)-len(t)-need+1
  while slack>0:
   i=max(range(len(t)),key=lambda i:t[i])
   if t[i]<=1:return False,0
   t[i]-=1;slack-=1
  if any(v<=0 for v in t):return False,0
  assert sum(v-1 for v in t)<need
  nonlocal joint_calls
  checked=0;seen_anchors=set()
  for i,(P,u) in enumerate(zip(groups,t)):
   for mask,_ in anchors(P,u):
    h=canon(mask)
    if h in seen_anchors:continue
    seen_anchors.add(h);checked+=1;Q=(1<<len(W0))-1;q=mask
    while q:
     j=(q&-q).bit_length()-1;q^=1<<j;Q&=A[j]
    # The anchor's own slice can contribute at most cap_i-u additional.
    ub=u
    for j,R in enumerate(groups):
     R&=Q
     if R not in cache:cache[R]=maxcl(R)
     ub+=cache[R]
     if ub>=need:break
    if ub>=need:
     h=canon(Q)
     if h not in joint_cache:
      joint_calls+=1;joint_cache[h]=maxcl(h)
     if joint_cache[h]+u>=need:
      wit=recover(Q,need-u);assert wit is not None
      S=C+[W[j] for j in range(len(W)) if (mask|wit)>>j&1]
      assert len(S)==len(set(S))==100 and all(hd(D(x),D(y))>=3 for x,y in itertools.combinations(S,2))
      Path('/tmp/a373-ANSWER.txt').write_text(''.join(''.join(map(str,D(x)[::-1]))+'\n' for x in S))
      print('VERIFIED ANSWER',k,flush=True);raise SystemExit(0)
  return True,checked
 need=100-len(C)
 # Compute every single-coordinate partition first (avoid exhausting all
 # runtime on one nested partition before discovering a simpler one).
 cache={};best=10**9;used=None;opts=[]
 for pos in itertools.combinations(range(7),1):
  groups={}
  for j,w in enumerate(W0):
   key=tuple(w[i] for i in pos);groups[key]=groups.get(key,0)|(1<<j)
  if len(groups)<2:continue
  deadline=time.monotonic()+5
  try:
   a=[]
   for m in groups.values():
    if m not in cache:cache[m]=maxcl(m)
    a.append(cache[m])
  except TimeoutError:continue
  b=sum(a)
  if b<best:best=b;used=(pos,a)
  if b<need:print(k,'EXCLUDED','need',need,'cap',b,'coord',pos,'slices',a,'nodes',nodes,flush=True);return True
  opts.append((b-need,max(m.bit_count() for m in groups.values()),pos,groups,a))
 for slack,_,pos,groups,a in sorted(opts):
  if slack>6:continue
  deadline=time.monotonic()+90
  try:ok,checked=nested(list(groups.values()),a,need)
  except TimeoutError:continue
  if ok:print(k,'EXCLUDED NESTED','need',need,'base cap',sum(a),'coord',pos,'slices',a,'anchors',checked,'joint calls',joint_calls,'nodes',nodes,flush=True);return True
 print(k,'OPEN','need',need,'best',best,'partition',used,'nodes',nodes,flush=True);return False
for k in map(int,sys.argv[1:]):load(k)
