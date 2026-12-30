"""Exact small-slice clique capacities, independent of SAT encoding."""
from pathlib import Path
import sys,itertools,time,json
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
 learned=set();records=[];checked=0
 def nested(groups,caps,need,pos):
  nonlocal checked
  t=list(caps);slack=sum(t)-len(t)-need+1
  while slack>0:
   i=max(range(len(t)),key=lambda i:t[i])
   if t[i]<=1:return
   t[i]-=1;slack-=1
  if any(v<=0 for v in t):return
  assert sum(v-1 for v in t)<need
  for i,(P,u) in enumerate(zip(groups,t)):
   for mask,_ in anchors(P,u):
    checked+=1;Q=(1<<len(W0))-1;q=mask
    while q:
     j=(q&-q).bit_length()-1;q^=1<<j;Q&=A[j]
    ub=u;conditional=[]
    for j,R in enumerate(groups):
     R&=Q
     if R not in cache:cache[R]=maxcl(R)
     v=cache[R];conditional.append(v);ub+=v
     if ub>=need:break
    if ub<need:
     if mask not in learned:
      learned.add(mask);records.append(dict(pos=pos,anchor=[j+1 for j in range(len(W0)) if mask>>j&1],caps=conditional,upper=ub,need=need))
 need=100-len(C)
 cache={};opts=[];bounds=[]
 for pos in itertools.combinations(range(7),1):
  groups={}
  for j,w in enumerate(W0):
   key=tuple(w[i] for i in pos);groups[key]=groups.get(key,0)|(1<<j)
  if len(groups)<2:continue
  deadline=time.monotonic()+3
  try:
   a=[]
   for key,m in groups.items():
    if m not in cache:cache[m]=maxcl(m)
    a.append(cache[m]);bounds.append(dict(pos=pos,key=key,cap=cache[m],variables=[j+1 for j in range(len(W0)) if m>>j&1]))
  except TimeoutError:continue
  b=sum(a)
  if b<need:print(k,'EXCLUDED',pos,b,'need',need,flush=True);return
  opts.append((b-need,max(m.bit_count() for m in groups.values()),pos,groups,a))
 for slack,_,pos,groups,a in sorted(opts):
  if slack>6:continue
  deadline=time.monotonic()+12
  try:nested(list(groups.values()),a,need,pos)
  except TimeoutError:pass
 out=p/f'order12-hardpool{k}-slice-learn.json'
 out.write_text(json.dumps(dict(k=k,need=need,bounds=bounds,records=records),separators=(',',':')))
 print(k,'learned',len(records),'anchors checked',checked,'nodes',nodes,flush=True)
for k in map(int,sys.argv[1:]):load(k)
