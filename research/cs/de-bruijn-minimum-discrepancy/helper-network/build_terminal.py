"""Construct representative-level terminal certificate (not full word).
Core cycles plus whole constant-buffer register orbits, with actual
same-tail swap witness edges. Uses the quartic root theorem for all
remaining private-compatible forced orbits."""
from cover_boundary import *
from random import Random
from collections import defaultdict
def Frotate(w,r):return w[r:]+tuple((x+1)%5 for x in w[:r])
def trans(w,q):return tuple((x+q)%5 for x in w)
def starbuf(a,g):return tuple(1+(x==a)-(x==(a+g)%5)for x in range(5))
def encode(w):
 z=0
 for a in w:z=5*z+a
 return z
def contact(h,v,z,Z):
 h,v=tuple(h),tuple(v);I=[i for i,(a,b)in enumerate(zip(h,v))if a!=b];assert len(I)==1
 i=I[0];delta=(v[i]-h[i])%5
 D=[B-A for A,B in zip(z,Z)]
 assert sorted(D)==[-1,0,0,0,1],(h,v,z,Z,D)
 a=D.index(1);b=D.index(-1);assert (b-a)%5==delta
 q=(a-h[i]-1)%5
 s,t=trans(Frotate(h,i),q),trans(Frotate(v,i),q)
 assert s[1:]==t[1:] and s!=t
 return encode(s),encode(t)
def solve(N,pa,pb):
 bad,RK,exc,R=go(N,pa,pb);st=time.monotonic()
 core=json.load(open(f'core/dbsymbolic-core-{N}-5.json'))
 Cfix=json.load(open(f'core-forced-contacts-{N}.json'))
 D=json.load(open(f'exception-attached-{N}.json'))
 B=json.load(open(f'boundary-covered-{N}.json'))
 assert not D['miss'] and not B['miss'],('unresolved',len(D['miss']),len(B['miss']))
 P=[5**i for i in range(N)]
 def code(h):return sum(a*p for a,p in zip(h,P))
 gap={};repword={};adj=defaultdict(dict)
 def vertex(h):
  h=tuple(h);k=key(h);g=(sum(h)-N)%5
  if k in gap:assert gap[k]==g
  gap[k]=g;repword.setdefault(k,h);adj[k]
  return k
 def edge(h,v):
  h,v=tuple(h),tuple(v);assert sum(x!=y for x,y in zip(h,v))==1
  a,b=vertex(h),vertex(v);assert a!=b and gap[a]!=gap[b]
  adj[a].setdefault(b,(h,v));adj[b].setdefault(a,(v,h))
 RD={code(h):h for h in R}
 for u,h in RD.items():
  vertex(h)
  for x,p in zip(h,P):
   for y in range(x+1,5):
    v=RD.get(u+(y-x)*p)
    if v is not None:edge(h,v)
 for n in ['root-connect-paths','halo-bridges']:
  for Q in json.load(open(f'{n}-{N}.json')):
   for h,v in zip(Q,Q[1:]):edge(h,v)
 for Q in D['attach']+B['paths']:
  R=Q['path']
  for h,v in zip(R,R[1:]):edge(h,v)
 req=defaultdict(lambda:31);Zcore={int(s):tuple(z)for s,z in core['buffers'].items()}
 ck={key(tuple(decode(s,N)))for s in Zcore}
 ordinary={};links=[];actual_contacts=[]
 # Connect compatible core cycles directly before assigning star-contact
 # requirements. The pair indices change with N.
 groups={int(s):i for i,C in enumerate(core['cycles'])for s in C}
 parent=list(range(len(core['cycles'])))
 def croot(i):
  while parent[i]!=i:i=parent[i]
  return i
 for s,z in Zcore.items():
  w=decode(s,N)
  for a in range(5):
   if a==w[0]:continue
   t=encode([a]+w[1:])
   if t not in groups:continue
   j,k=croot(groups[s]),croot(groups[t])
   if j==k:continue
   zz=list(z);zz[(w[0]+1)%5]+=1;zz[(a+1)%5]-=1
   if tuple(zz)!=Zcore[t]:continue
   parent[max(j,k)]=min(j,k);links.append((s,t))
 print('direct core links',len(links),flush=True)
 # All paths are part of the colored graph, but each connected group
 # needs only one actual core-to-star contact.
 joined=set()
 for C in Cfix:
  group=croot(C['cycle'])
  H=C['path']
  for h,v in zip(H,H[1:]):edge(h,v)
  if group in joined:
   # Skipping additional contacts is safe when no auxiliary nonstar
   # orbit was introduced by that contact.
   assert not C['nonstar chain']
   continue
  joined.add(group)
  if H:k=vertex(H[0])
  elif C['nonstar chain']:k=key(tuple(C['nonstar chain'][-1][2]))
  else:k=key(tuple(decode(C['t'],N)))
  assert k in gap and gap[k]==C['gap']
  if C['gap']!=0:req[k]&=1<<C['anchor']
  s,t=C['s'],C['t'];links.append((s,t))
  for W,z,V,Z in C['nonstar chain']:
   k0=key(tuple(W));z=tuple(z);Z=tuple(Z)
   assert k0 not in gap and k0 not in ck
   if k0 in ordinary:assert ordinary[k0][1]==z
   ordinary[k0]=(tuple(W),z)
   links.append(contact(W,V,z,Z))
  actual_contacts.append(C)
 assert all(req.values())
 assert len(joined)==len({croot(i)for i in range(len(parent))})
 assert not set(gap)&(set(ordinary)|ck)
 print(N,'free graph',len(adj),'links',sum(map(len,adj.values()))//2,'nonstar/forced core bridges',len(ordinary),'anchor req',len(req),'build sec',round(time.monotonic()-st,3),flush=True)
 # Exact tree DP on graph, with fixed anchors from actual core contacts.
 roots=list(adj);rng=Random(1234);ass=None
 for trial in range(6):
  root=next(iter(req))if trial==0 else rng.choice(roots)
  parent={root:None};order=[root];children=defaultdict(list)
  if trial<3:
   for u in order:
    for v in sorted(adj[u]):
     if v not in parent:parent[v]=u;order.append(v);children[u].append(v)
  else:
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
    mask &= sum(1<<a for a in range(5)if ok[v]&(1<<a|1<<((a-d)%5)))
   ok[u]=mask
  print('tree trial',trial,'allowed root anchors',ok[root],flush=True)
  if not ok[root]:continue
  ass={root:next(a for a in range(5)if ok[root]>>a&1)}
  for u in order[1:]:
   p=parent[u];d=(gap[u]-gap[p])%5
   ass[u]=next(a for a in (ass[p],(ass[p]-d)%5)if ok[u]>>a&1)
  assert all(mask>>ass[k]&1 for k,mask in req.items())
  break
 if ass is None:raise AssertionError('anchor tree failed')
 for k,w in repword.items():ordinary[k]=(w,starbuf(ass[k],gap[k]))
 for u in order[1:]:
  p=parent[u];h,v=adj[p][u]
  links.append(contact(h,v,ordinary[p][1],ordinary[u][1]))
 for C in D['attach']:
  w,h=tuple(C['source']),tuple(C['helper']);k,q=key(w),key(h);z=(1,1,1,1,1)
  assert q in ordinary and q in gap and not free(w)
  assert gap[q]==(h[C['i']]-w[C['i']])%5
  if k in ck or k in ordinary:continue
  ordinary[k]=(w,z);links.append(contact(w,h,z,ordinary[q][1]))
 print('ordinary whole orbits',len(ordinary),'core cycles',len(core['cycles']),'swap witnesses',len(links),'required roots+exceptions incl core',len(RK|exc),'total',round(time.monotonic()-st,3),flush=True)
 assert RK|exc<=set(ordinary)|ck
 data={'N':N,'promotion':os.environ.get('DB_EXTRA_BLOCK_SUFFIX',''),'core':core,'ordinary':[[encode(w),list(z)]for w,z in ordinary.values()],'links':links,'counts':{'root_helpers':len(RK),'exceptional_sources':len(exc)}}
 import gzip
 name=f'terminal-seed-{N}.json.gz'
 with gzip.open(name,'wt',compresslevel=6)as f:json.dump(data,f,separators=(',',':'))
 print(name,flush=True)
if __name__=='__main__':
 pa=json.load(open(prev/'rare_collision_patterns.json'));pb=patterns()
 for n in map(int,sys.argv[1:]):solve(n,pa,pb)
