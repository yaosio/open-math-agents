"""Exact zero-cover criterion for zero-restricted weak poles.
Sufficient for any pole accepting the corresponding zero-containing states.
"""
import itertools,collections,time
def submaskbits(m):
 z=0;s=m
 while True:
  z|=1<<s
  if not s:return z
  s=(s-1)&m
def check(n,edges):
 T=time.monotonic();flow={}
 for es in itertools.product(range(3),repeat=len(edges)):
  r=[0]*n;covered=0
  for (a,b),t in zip(edges,es):
   r[a]+=t;r[b]-=t
   if t==0:covered|=(1<<a)|(1<<b)
  key=tuple(x%3 for x in r);flow[key]=flow.get(key,0)|submaskbits(covered)
 charges=[r for r in itertools.product(range(3),repeat=n) if sum(r)%3==0]
 via={}
 for mask in range(1<<len(edges)):
  a=[set() for _ in range(n)];covered=0
  for i,(u,v) in enumerate(edges):
   if mask>>i&1:covered|=(1<<u)|(1<<v)
   else:a[u].add(v);a[v].add(u)
  left=set(range(n));comps=[]
  while left:
   q=[left.pop()]
   for v in q:
    for w in a[v]:
     if w in left:left.remove(w);q.append(w)
   comps.append(q)
  bv=submaskbits(covered)
  for r in charges:
   if all(sum(r[v] for v in c)%3==0 for c in comps):via[r]=via.get(r,0)|bv
 assert flow==via
 print(n,'vertices',len(edges),'edges',len(charges)*(1<<n),'input pairs',sum(v.bit_count() for v in flow.values()),'feasible pairs',round(time.monotonic()-T,6),'seconds',flush=True)
def construct(frame,charge,Z):
 # Z is a set of unordered edge pairs. Every remaining connected component
 # must have charge sum zero. BFS routes every residual to its root.
 t={}
 for u,v in Z:t[u,v]=t[v,u]=0
 parent={};order=[]
 for root in range(len(frame)):
  if root in parent:continue
  parent[root]=None;q=[root]
  for v in q:
   for w in frame[v]:
    if (min(v,w),max(v,w)) in Z:continue
    if w not in parent:parent[w]=v;q.append(w)
  assert sum(charge[v] for v in q)%3==0
  order+=q
 for v in range(len(frame)):
  for w in frame[v]:
   if parent[v]!=w and parent[w]!=v:t[v,w]=0
 for v in reversed(order):
  r=(charge[v]-sum(t[v,w] for w in frame[v] if w!=parent[v]))%3
  if parent[v] is None:assert r==0
  else:t[v,parent[v]]=r;t[parent[v],v]=(-r)%3
 assert all(sum(t[v,w] for w in frame[v])%3==charge[v]%3 for v in range(len(frame)))
 return t
if __name__=='__main__':
 check(4,list(itertools.combinations(range(4),2)))
 check(6,[(a,b) for a in range(3) for b in range(3,6)])
 check(6,[(a,b) for a,b in itertools.combinations(range(6),2) if a//3==b//3 or b-a==3])
 check(4,[(0,1),(0,2),(0,3)]) # negative control: forced all three edges nonzero at weak center
