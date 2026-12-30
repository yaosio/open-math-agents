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
 nodes=0;deadline=time.monotonic()+20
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
  checked=0
  for i,(P,u) in enumerate(zip(groups,t)):
   for mask,_ in anchors(P,u):
    checked+=1;Q=(1<<len(W0))-1;q=mask
    while q:
     j=(q&-q).bit_length()-1;q^=1<<j;Q&=A[j]
    # The anchor's own slice can contribute at most cap_i-u additional.
    ub=caps[i]
    for j,R in enumerate(groups):
     if i==j:continue
     R&=Q
     if R not in cache:cache[R]=maxcl(R)
     ub+=cache[R]
     if ub>=need:break
    if ub>=need:return False,checked
  return True,checked
 need=100-len(C)
 # Test every varying coordinate; cache exact capacities for repeated slices.
 cache={};best=10**9;used=None
 # Partition by one or two coordinates, smallest maximum slice first.
 opts=[]
 for r in (1,2):
  for pos in itertools.combinations(range(7),r):
   groups={}
   for j,w in enumerate(W0):
    key=tuple(w[i] for i in pos);groups[key]=groups.get(key,0)|(1<<j)
   if len(groups)<2:continue
   opts.append((max(m.bit_count() for m in groups.values()),pos,groups))
 # Prefer single coordinate with nearly equal slices first for strong caps.
 opts.sort(key=lambda q:(len(q[1]),q[0]))
 for _,pos,groups in opts:
  try:
   a=[]
   for m in groups.values():
    if m not in cache:cache[m]=maxcl(m)
    a.append(cache[m])
  except TimeoutError:break
  b=sum(a)
  if b<best:best=b;used=(pos,a)
  if b<need:print(k,'EXCLUDED','need',need,'cap',b,'coord',pos,'slices',a,'nodes',nodes,flush=True);return True
  if len(pos)==1 and b-need<=5:
   try:ok,checked=nested(list(groups.values()),a,need)
   except TimeoutError:break
   if ok:print(k,'EXCLUDED NESTED','need',need,'base cap',b,'coord',pos,'slices',a,'anchors',checked,'nodes',nodes,flush=True);return True

 # Pair-coordinate partitions often weak; prioritize nested one-coordinate
 # caps with small slack before spending time on many extra partitions.
 print(k,'OPEN','need',need,'best',best,'partition',used,'nodes',nodes,flush=True);return False
for k in map(int,sys.argv[1:]):load(k)
