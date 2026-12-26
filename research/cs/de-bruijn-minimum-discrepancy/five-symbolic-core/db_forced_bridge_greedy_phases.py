"""Test whether a rooted spanning selection of forced-to-forced marker
detours can use consistent star colors on every intermediate orbit.
This is not yet a full core connection or all-order proof."""
import json,sys,collections,time,random,heapq,itertools
from db_A_pair_gadget import encode,decode
def go(n):
 st=time.perf_counter();m=5**(n-1);F=lambda s:s%m*5+(s//m+1)%5
 D=json.load(open(f'dbterminal-sparse-{n}-5.json'));B=json.load(open(f'dbforced-bridge-multi-{n}.json'))
 oid={int(s):-1 for s in D['core']['next']}
 for o,(s,z) in enumerate(D['ordinary']):
  a=s
  while a not in oid:oid[a]=o;a=F(a)
  assert a==s
 nodes=set(map(int,B['reps']));adj=collections.defaultdict(list)
 for x,y,s,r,u,t,p,q in B['edges']:
  a,b=oid[r],oid[u];assert a not in nodes and b not in nodes
  adj[x].append((y,a,p,b,q));adj[y].append((x,a,p,b,q))
 best=0
 for trial in range(2):
  rng=random.Random(trial);root=min(nodes)if not trial else rng.choice(sorted(nodes))
  assigned={};grown={root};order=[root];path=[];bad=0
  heap=[];deg={v:len(set(a[0]for a in adj[v]))for v in nodes}
  def offer(x):
   for y,a,p,b,q in adj[x]:
    if y in grown:continue
    if (a in assigned and assigned[a]!=p) or (b in assigned and assigned[b]!=q):continue
    # First connect vertices with few possible forced neighbors.
    heapq.heappush(heap,(deg[y],-(int(a in assigned)+int(b in assigned)),rng.random(),x,y,a,p,b,q))
  offer(root)
  while heap:
   _,_,_,x,y,a,p,b,q=heapq.heappop(heap)
   if y in grown:continue
   if (a in assigned and assigned[a]!=p) or (b in assigned and assigned[b]!=q):bad+=1;continue
   assigned[a]=p;assigned[b]=q;grown.add(y);order.append(y);path.append((x,y,a,p,b,q));offer(y)
  # Repair a blocked terminal by replacing a witness on one existing
  # tree edge (the forced spanning tree itself does not change).
  usage=collections.defaultdict(set)
  for e,(x,y,a,p,b,q) in enumerate(path):
   usage[a].add(e);usage[b].add(e)
  def remove(e):
   x,y,a,p,b,q=path[e]
   for v in {a,b}:
    usage[v].remove(e)
    if not usage[v]:assigned.pop(v,None)
  def install(e,edge):
   x,y,a,p,b,q=edge
   if e==len(path):path.append(edge)
   else:path[e]=edge
   for v,z in ((a,p),(b,q)):
    assert v not in assigned or assigned[v]==z
    usage[v].add(e);assigned[v]=z
  repairs=0
  while len(grown)<len(nodes):
   changed=False
   for y in sorted(nodes-grown,key=lambda y:deg[y]):
    for x,a,p,b,q in adj[y]:
     if x not in grown:continue
     conflicted=set()
     for v,z in ((a,p),(b,q)):
      if v in assigned and assigned[v]!=z:conflicted.update(usage[v])
     if len(conflicted)>1:continue
     if not conflicted:
      install(len(path),(x,y,a,p,b,q));grown.add(y);changed=True;break
     e=next(iter(conflicted));old=path[e];u,v=old[:2];remove(e)
     if (a in assigned and assigned[a]!=p) or (b in assigned and assigned[b]!=q):
      install(e,old);continue
     for v2,c,r,d,t in adj[u]:
      if v2!=v:continue
      if (c in assigned and assigned[c]!=r) or (d in assigned and assigned[d]!=t):continue
      M={a:p,b:q}
      if (c in M and M[c]!=r) or (d in M and M[d]!=t):continue
      install(e,(u,v,c,r,d,t));install(len(path),(x,y,a,p,b,q));grown.add(y);changed=True;repairs+=1;break
     if changed:break
     install(e,old)
   if not changed:break
  # Alternate ternary phases only for the handful of stranded terminals.
  # They were deliberately omitted in the initial inexpensive pass.
  phase_rep=collections.defaultdict(list)
  for w in itertools.product(range(3),repeat=n):
   s=encode(w);o=oid[s]
   if o in nodes and o not in grown:phase_rep[o].append((s,w))
  ps=[5**(n-1-i)for i in range(n)]
  for y,rs in phase_rep.items():
   if y in grown:continue
   hit=False
   for s,w in rs:
    if hit:break
    for i,j in itertools.permutations(range(n),2):
     if hit:break
     a,b=w[i],w[j]
     for c in range(3):
      if hit:break
      if c==a:continue
      d=(a+b-c)%5
      if d>=3 or d==b:continue
      t=s+(c-a)*ps[i]+(d-b)*ps[j];x=oid[t]
      if x not in grown:continue
      for z in (3,4):
       r=s+(z-a)*ps[i];u=r+(d-b)*ps[j];v1=oid.get(r,-1);v2=oid.get(u,-1)
       if v1<0 or v2<0 or v1 in nodes or v2 in nodes:continue
       p,q=(z-a)%5,(z-c)%5
       if v1==v2 and p!=q:continue
       if (v1 in assigned and assigned[v1]!=p) or (v2 in assigned and assigned[v2]!=q):continue
       install(len(path),(x,y,v1,p,v2,q));grown.add(y);hit=True;break
  print('alternate phases',n,trial,'reached',len(grown),'of',len(nodes),flush=True)
  if len(grown)<len(nodes):
   print('stranded patterns', [decode(int(B['reps'][str(y)]),n)for y in sorted(nodes-grown)[:10]],flush=True)
  print('repair',n,trial,'reached',len(grown),'replaced witnesses',repairs,flush=True)
  if len(grown)>best:
   best=len(grown)
   print(n,'trial',trial,'root',root,'reached',best,'of',len(nodes),'free connectors',len(assigned),'rejected overlaps',bad,'sec',round(time.perf_counter()-st,3),flush=True)
   if best==len(nodes):
    json.dump({'root':root,'bridge_tree':path,'colors':assigned},open(f'dbforced-bridge-greedy-phases-{n}.json','w'))
    break
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):go(n)
