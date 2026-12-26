"""Cover every free neighbor of a nonflexible core or nonstar bridge.
These are exactly the extra boundary conditions of GenericAssembly.Inv.
Use the connected star network and exact rare-colour oracle."""
from attach_exceptions import *
def star(z):
 return any(z==tuple(1+(a==A)-(a==D)for a in range(5))for A in range(5)for D in range(5))
def load_network(N,pa,pb):
 bad,RK,exc,R=go(N,pa,pb);core=json.load(open(f'core/dbsymbolic-core-{N}-5.json'));contacts=json.load(open(f'core-forced-contacts-{N}.json'));net=Network(N,bad,R,core,contacts)
 D=json.load(open(f'exception-attached-{N}.json'))
 for C in D['attach']:
  for h in C['path']:net.add(h)
  v=tuple(C['helper']);assert net.colors[key(v)]==(v[C['i']]-C['source'][C['i']])%5
  net.cover.add(key(tuple(C['source'])))
 return net,core,contacts,D['miss']
def boundary_keys(N,core,contacts):
 by=defaultdict(set)
 for s,z in core['buffers'].items():by[key(tuple(decode(int(s),N)))].add(tuple(z))
 for C in contacts:
  for w,z,v,zz in C['nonstar chain']:by[key(tuple(w))].add(tuple(z))
 nonflex=[k for k,Z in by.items()if free(rep(k))and not(len(Z)==1 and star(next(iter(Z))))]
 B=set()
 for d in nonflex:
  w=rep(d)
  for i,x in enumerate(w):
   for y in range(5):
    if x==y:continue
    u=w[:i]+(y,)+w[i+1:]
    if free(u):B.add(key(u))
 return nonflex,B
def all_orient(k,N):
 seen=set()
 for w in phases(rep(k)):
  for q in range(5):
   u=tuple((a+q)%5 for a in w)
   if u not in seen:seen.add(u);yield u
def try_boundary(net,k,budget=100):
 og,pair=net.oracle(k)
 if og!=-1:
  R=net.sorting(k,og)
  if R is not None:return R,'sorting'
 opts=[]
 for h in all_orient(k,net.N):
  if net.allowed(h,k):opts.append(h)
 # Do all cheap one-edit attempts first.
 for h in opts:
  R=net.connect1(h)
  if R is not None:return R,'one edit'
 for h in opts[:budget]:
  R=net.connect2(h)
  if R is not None:return R,'two edits'
 # One more edit to a free compatible intermediary, then direct.
 for h in opts[:min(20,budget)]:
  for i,x in enumerate(h):
   for y in range(5):
    if y==x:continue
    v=h[:i]+(y,)+h[i+1:]
    if not net.allowed(v)or key(v)==k:continue
    R=net.connect2(v)
    if R is not None and all(key(u)!=k for u in R):
     return [h]+R,'three edits'
 return None,None
def run(N,pa,pb):
 net,core,contacts,miss=load_network(N,pa,pb);st=time.monotonic()
 nonflex,B=boundary_keys(N,core,contacts);todo=B-set(net.colors)-net.block
 print(N,'nonflexible free orbits',len(nonflex),'free-neighbor targets',len(B),'not yet covered',len(todo),'exception forced misses',len(miss),flush=True)
 paths=[];missing=[];C=Counter()
 for k in sorted(todo):
  if k in net.colors:continue
  R,how=try_boundary(net,k)
  if R is None:
   C['miss']+=1;missing.append(k);continue
  assert key(R[0])==k and key(R[-1])in net.colors
  for u,v in zip(R,R[1:]):assert sum(a!=b for a,b in zip(u,v))==1
  for u in R:net.add(u)
  paths.append({'target':k,'path':R});C[how]+=1
 remaining=B-set(net.colors)-net.block
 assert remaining==set(missing)
 print(N,'boundary paths',C,'remaining',len(remaining),'network',len(net.colors),'sec',round(time.monotonic()-st,3),flush=True)
 json.dump({'paths':paths,'miss':missing,'boundary':sorted(B),'nonflex':nonflex},open(f'boundary-covered-{N}.json','w'))
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):run(n,pa,pb)
