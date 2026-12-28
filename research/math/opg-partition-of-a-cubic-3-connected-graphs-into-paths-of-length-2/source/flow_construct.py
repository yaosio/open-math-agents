"""Construct P3-factors of mixed-residue 3-pole substitutions by a Z/3 flow.
Weak poles must have a spanning forest whose cotree edges form a matching.
Full poles induce a connected nonempty subgraph; weak poles are zero-port complete.
"""
from signatures import *
import random,time
def local_witnesses(adj,v):
 n=len(adj);verts=[i for i in range(n) if i!=v];ports=[i for i in verts if adj[v]>>i&1]
 full=((1<<n)-1)^(1<<v);path=[set() for _ in adj];triples={}
 for c in verts:
  for a,b in itertools.combinations([i for i in verts if adj[c]>>i&1],2):
   m=(1<<a)|(1<<c)|(1<<b);triples[m]=(a,c,b)
   for i in (a,b,c):path[i].add(m)
 @functools.lru_cache(None)
 def cover(m):
  if not m:return ()
  v=(m&-m).bit_length()-1
  for p in path[v]:
   if p&m==p:
    z=cover(m^p)
    if z is not None:return (triples[p],)+z
  return None
 def witness(s):
  m=full;cent=[];external={}
  for i,t in enumerate(s):
   p=ports[i]
   if t:m^=1<<p;external[i]=[p]
   if t==2:cent.append(i)
  def rec(j,mm):
   if j==len(cent):return cover(mm)
   i=cent[j];p=ports[i];a=adj[p]&mm
   while a:
    b=a&-a;a^=b;external[i]=[p,b.bit_length()-1]
    ans=rec(j+1,mm^b)
    if ans is not None:return ans
   return None
  z=rec(0,m)
  if z is None:return None
  return z,external.copy()
 ans={}
 for s in STATES:
  if sum(s)%3==(n-1)%3:
   w=witness(s)
   if w is not None:ans[s]=w
 assert frozenset(ans)==signature(adj,v)
 return {'verts':verts,'ports':ports,'adj':adj,'wit':ans,'r':(n-1)%3,'full':len(ans)==9}
def flow(frame,poles):
 N=len(frame);weak={v for v in range(N) if not poles[v]['full']};strong=set(range(N))-weak
 assert strong and sum(p['r'] for p in poles)%3==0
 t={};parentw={};orderw=[]
 for v in sorted(weak):
  assert all(s in poles[v]['wit'] for s in STATES if sum(s)%3==poles[v]['r'] and 0 in s)
  if v in parentw:continue
  parentw[v]=None;q=[v]
  for u in q:
   for w in frame[u]:
    if w in weak and w not in parentw:parentw[w]=u;q.append(w)
  orderw+=q
 for u in weak:
  cotree=[w for w in frame[u] if w in weak and parentw[u]!=w and parentw[w]!=u]
  assert len(cotree)<=1, 'chosen weak spanning forest has non-matching cotree'
  for w in cotree:t[u,w]=0;t[w,u]=0
 for u in orderw:
  options=[s for s in poles[u]['wit'] if all((u,w) not in t or t[u,w]==s[j] for j,w in enumerate(frame[u]))]
  assert options
  s=options[0]
  for j,v in enumerate(frame[u]):
   if (u,v) in t:assert t[u,v]==s[j]
   else:t[u,v]=s[j];t[v,u]=(-s[j])%3
 # build a spanning tree on strong subgraph; non-tree edges take 0
 root=min(strong);order=[root];parent={root:None}
 for v in order:
  for w in frame[v]:
   if w in strong and w not in parent:parent[w]=v;order.append(w)
 assert set(order)==strong
 for v in strong:
  for w in frame[v]:
   if w in strong and parent[v]!=w and parent[w]!=v:t[v,w]=0
 # solve tree leaf to root
 for v in reversed(order):
  residual=(poles[v]['r']-sum(t[v,w] for w in frame[v] if w!=parent[v]))%3
  if parent[v] is not None:t[v,parent[v]]=residual;t[parent[v],v]=(-residual)%3
  else:assert residual==0
 for v in range(N):
  s=tuple(t[v,w] for w in frame[v]);assert s in poles[v]['wit']
  for w in frame[v]:assert (t[v,w]+t[w,v])%3==0
 return t
def materialize(frame,poles,t):
 ids=[];a=[];factor=[];stub={}
 for v,p in enumerate(poles):
  ren={x:len(a)+i for i,x in enumerate(p['verts'])};ids.append(ren);a.extend([set() for _ in ren])
  for x in p['verts']:
   for y in p['verts']:
    if p['adj'][x]>>y&1:a[ren[x]].add(ren[y])
  s=tuple(t[v,w] for w in frame[v]);internal,external=p['wit'][s]
  factor.extend(tuple(ren[x] for x in tri) for tri in internal)
  for i,u in external.items():stub[v,frame[v][i]]=[ren[x] for x in u]
 for v in range(len(frame)):
  for i,w in enumerate(frame[v]):
   if v>w:continue
   j=frame[w].index(v);p=ids[v][poles[v]['ports'][i]];q=ids[w][poles[w]['ports'][j]]
   a[p].add(q);a[q].add(p)
   if t[v,w]==1:factor.append(tuple(stub[v,w]+stub[w,v]))
   if t[v,w]==2:factor.append(tuple(stub[w,v]+stub[v,w]))
 assert all(len(x)==3 for x in a)
 assert sorted(itertools.chain.from_iterable(factor))==list(range(len(a)))
 assert all(b in a[x] and c in a[b] for x,b,c in factor)
 return a,factor
def main():
 testers=json.load(open('p3/results/testers.json'));full={};weak={}
 for t in testers:
  p=local_witnesses(decode(t['g6'].encode()),t['v'])
  (full if p['full'] else weak).setdefault(p['r'],p)
 assert set(full)=={0,1,2} and set(weak)=={0,1,2}
 rng=random.Random(913);summary=[]
 for k in (5,20,100,1000,5000):
  frame=[[((v%k)-1)%k+v//k*k,((v%k)+1)%k+v//k*k,(v+k)%(2*k)] for v in range(2*k)]
  poles=[(weak if v<k else full)[rng.randrange(3)] for v in range(2*k)]
  poles[-1]=full[(poles[-1]['r']-sum(p['r'] for p in poles))%3]
  ts=time.monotonic();t=flow(frame,poles);flow_secs=time.monotonic()-ts
  a,f=materialize(frame,poles,t);total=time.monotonic()-ts
  print('frame',2*k,'weak',k,'vertices',len(a),'triples',len(f),'flow seconds',round(flow_secs,6),'total',round(total,6),flush=True)
  summary.append({'frame':2*k,'weak':k,'vertices':len(a),'triples':len(f),'flow_seconds':flow_secs,'total_seconds':total})
 pathlib.Path('p3/results/mixed-flow.json').write_text(json.dumps(summary,indent=2))
if __name__=='__main__':main()
