"""Exact five-state tree DP aligning all actual core contact anchors
in the connected canonical gap network. A contact of gap increment
delta permits anchor unchanged or anchor minus delta."""
from roots_global import *
from pathlib import Path
from collections import defaultdict,deque,Counter
from random import Random
sys.path.insert(0,str(Path(__file__).parent/'core'))
from db_A_pair_gadget import decode
def solve(N,pa,pb):
 bad,rootK,exc,R=go(N,pa,pb);st=time.monotonic()
 P=[5**i for i in range(N)]
 def code(h):return sum(a*p for a,p in zip(h,P))
 adj=defaultdict(set);gap={};words={}
 def vertex(h):
  h=tuple(h);k=key(h);g=(sum(h)-N)%5
  if k in gap:assert gap[k]==g
  gap[k]=g;words[k]=h;adj[k]
  return k
 def edge(h,v):
  h,v=tuple(h),tuple(v);assert sum(x!=y for x,y in zip(h,v))==1
  a,b=vertex(h),vertex(v);assert a!=b and gap[a]!=gap[b]
  adj[a].add(b);adj[b].add(a)
 D={code(h):h for h in R}
 for u,h in D.items():
  vertex(h)
  for x,p in zip(h,P):
   for y in range(x+1,5):
    v=D.get(u+(y-x)*p)
    if v is not None:edge(h,v)
 for n in ['root-connect-paths','halo-bridges']:
  for q in json.load(open(f'{n}-{N}.json')):
   for h,v in zip(q,q[1:]):edge(h,v)
 req=defaultdict(lambda:31)
 contacts=json.load(open(f'core-forced-contacts-{N}.json'))
 for C in contacts:
  if C['cycle']==4:continue # direct valid core-core swap joins cycles 2 and 4
  H=C['path']
  for h,v in zip(H,H[1:]):edge(h,v)
  if H:k=vertex(H[0])
  elif C['nonstar chain']:k=key(tuple(C['nonstar chain'][-1][2]))
  else:k=key(tuple(decode(C['t'],N)))
  assert k in gap and gap[k]==C['gap']
  if C['gap']!=0:req[k]&=1<<C['anchor']
 assert all(req.values());print(N,'graph nodes',len(adj),'edges',sum(map(len,adj.values()))//2,'anchor terminals',len(req),'build',round(time.monotonic()-st,3),flush=True)
 # Build spanning tree; bottom-up exact finite DP.
 roots=list(adj);rng=Random(1234)
 for trial in range(4):
  root=next(iter(req))if trial==0 else rng.choice(roots)
  parent={root:None};order=[root];children=defaultdict(list)
  if trial<2:
   for u in order:
    for v in sorted(adj[u]):
     if v not in parent:parent[v]=u;order.append(v);children[u].append(v)
  else:
   # DFS gives longer tree routes, often useful for anchor flexibility.
   stack=[root]
   while stack:
    u=stack.pop();V=sorted(adj[u]);rng.shuffle(V)
    for v in V:
     if v not in parent:parent[v]=u;stack.append(v);order.append(v);children[u].append(v)
  assert len(order)==len(adj)
  ok={}
  for u in reversed(order):
   mask=req.get(u,31)
   for v in children[u]:
    d=(gap[v]-gap[u])%5
    mask &= sum(1<<a for a in range(5)if (ok[v]&(1<<a|1<<((a-d)%5))))
   ok[u]=mask
  print('tree trial',trial,'allowed root anchors',ok[root],'sec',round(time.monotonic()-st,3),flush=True)
  if not ok[root]:continue
  ass={root:next(a for a in range(5)if ok[root]>>a&1)}
  for u in order[1:]:
   p=parent[u];d=(gap[u]-gap[p])%5
   ass[u]=next(a for a in (ass[p],(ass[p]-d)%5)if ok[u]>>a&1)
  assert all(mask>>ass[k]&1 for k,mask in req.items())
  for u in order[1:]:
   p=parent[u];assert ass[u]in (ass[p],(ass[p]-(gap[u]-gap[p]))%5)
  print('ALL anchor terminals aligned',len(contacts),'assignment nodes',len(ass),'sec',round(time.monotonic()-st,3),flush=True)
  # Deterministic regeneration possible; save compact chosen assignment
  # order mapping if needed. No claim full terminal condition yet.
  json.dump({'root':list(root),'anchors':[[''.join(map(str,k)),ass[k]]for k in order]},open(f'anchor-assignment-{N}.json','w'))
  return
 print('NO anchor tree found',flush=True)
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):solve(n,pa,pb)
