"""Use four phase-twisted ICR cycles with a fixed symbolic depth pattern.
An outside orbit can join several components through disjoint eligible swaps.
All graph growth is deterministic or seeded greedy; no SAT over full words."""
from quaternary_template import calc
import random,time,json,sys,heapq
from collections import defaultdict
def solve(n,tries):
 k=4;m=k**(n-1);L=k**n
 F=lambda s:s%m*k+(s//m+1)%k
 I=lambda s:s//m
 def allowed(s,d):
  a=[];z=s
  for _ in range(n):a.append(z%k);z//=k
  return not(len(set(a))==1 and d==a[0])and not(set(a)|{d}<={0,1})and not(set(a)|{d}<={1,2})
 d0,p0,_=calc(n)
 for s in d0:
  if s not in p0:p0[s]=F(s)
 core=set(d0)
 # full original orbits; core twisted components retained separately.
 O=[];oid=[-1]*L;A=[];seen=bytearray(L)
 for s in range(L):
  if seen[s]:continue
  q=[];v=s
  while not seen[v]:seen[v]=1;q.append(v);v=F(v)
  j=len(O)
  for v in q:oid[v]=j
  O.append(q);A.append({d for d in range(4) if all(allowed(v,d)for v in q)})
 coreIds={oid[s]for s in core}
 forced={o for o in range(len(O)) if len(A[o])==1 and o not in coreIds}
 targets={}
 for o,q in enumerate(O):
  for d in A[o]:
   ts=set()
   for s in q:
    v=(d-1)%4*m+s%m;j=oid[v]
    if j in forced and (I(s)+1)%4 in A[j]:ts.add(j)
   targets[o,d]=ts
 print('forced count',len(forced),flush=True)
 # each current component index
 rem=set(core);C=[]
 while rem:
  s=min(rem);q=s;l=[]
  while q in rem:rem.remove(q);l.append(q);q=p0[q]
  C.append(l)
 print('start',n,len(O),'core comps',len(C),flush=True)
 st=time.perf_counter();best=0
 for tr in range(tries):
  r=random.Random(42+tr);p=dict(p0);d=dict(d0);grown=set(coreIds);comp={s:i for i,q in enumerate(C)for s in q};parent=list(range(len(C)+len(O)))
  def root(x):
   while parent[x]!=x:parent[x]=parent[parent[x]];x=parent[x]
   return x
  def join(u,v):
   x,y=root(comp[u]),root(comp[v]);assert x!=y;parent[y]=x
   p[u],p[v]=p[v],p[u]
  # Candidate joins indexed by outside orbit/depth. A state has exactly one
  # possible partner. Existing frontier edges never change except if used.
  edges=defaultdict(list);seenFront=set();heap=[];heapActive=False
  def add(s):
   if p[s]!=F(s):return
   b=(d[s]-1)%k;v=b*m+s%m;o=oid[v]
   if o in grown:return
   dn=(I(s)+1)%k
   if dn in A[o]:
    edges[o,dn].append((s,v))
    if heapActive:heapq.heappush(heap,(len(A[o]),-len(targets[o,dn]-grown),r.random(),o,dn,s,v))
  for s in core:add(s)
  steps=[];first=0
  while edges and not heapActive:
   # Select candidate with most component merges, forced depth first.
   opts=[]
   dead=[]
   for (o,dn),ls in edges.items():
    if o in grown:dead.append((o,dn));continue
    D={}
    for u,v in ls:
     if p[u]!=F(u):continue
     D.setdefault(root(comp[u]),[]).append((u,v))
    if D:opts.append((-len(D),len(A[o]),-len(targets[o,dn]-grown),r.random(),o,dn,D))
    else:dead.append((o,dn))
   for key in dead:edges.pop(key,None)
   if not opts:break
   _,_,_,_,o,dn,D=min(opts,key=lambda x:x[:4])
   grown.add(o)
   idx=len(C)+o
   for s in O[o]:p[s]=F(s);d[s]=dn;comp[s]=idx
   swaps=[]
   # choose one distinct destination from each different component.
   used=set()
   for x,ls in D.items():
    ls=[(u,v)for u,v in ls if v not in used and root(comp[u])!=root(idx)]
    if not ls:continue
    u,v=r.choice(ls);join(u,v);used.add(v);swaps.append((u,v))
   steps.append((o,dn,swaps))
   for s in O[o]:add(s)
   if len({root(i)for i in range(len(C))})==1 and not first:
    first=len(grown);heapActive=True
    for (o,dn),ls in edges.items():
     if o in grown:continue
     for u,v in ls:
      if p[u]==F(u):heapq.heappush(heap,(len(A[o]),-len(targets[o,dn]-grown),r.random(),o,dn,u,v))
  while heap:
   a,score,rand,o,dn,u,v=heapq.heappop(heap)
   if o in grown or p[u]!=F(u):continue
   now=-len(targets[o,dn]-grown)
   if score!=now:heapq.heappush(heap,(a,now,rand,o,dn,u,v));continue
   grown.add(o);idx=len(C)+o
   for s in O[o]:p[s]=F(s);d[s]=dn;comp[s]=idx
   join(u,v)
   steps.append((o,dn,[(u,v)]))
   for s in O[o]:add(s)
  best=max(best,len(grown))
  if len(grown)==len(O) and len({root(i)for i in range(len(C))})==1:
   s=0;word=[];visited=bytearray(L)
   while not visited[s]:visited[s]=1;word.append(I(s));s=p[s]
   assert len(word)==L and s==0
   cnt=[0]*k;lo=[[0]*k for _ in range(k)];hi=[[0]*k for _ in range(k)]
   for c in word:
    cnt[c]+=1
    for a in range(k):
     for b in range(k):
      x=cnt[a]-cnt[b];lo[a][b]=min(lo[a][b],x);hi[a][b]=max(hi[a][b],x)
   assert max(hi[a][b]-lo[a][b]for a in range(k)for b in range(k))<=n
   print('FOUND',n,'core joined at',first,'orbits','try',tr,'sec',round(time.perf_counter()-st,3),flush=True)
   json.dump({'word':word,'steps':steps,'orbits':[q[0]for q in O]},open(f'quaternary-heap-{n}.json','w'))
   return
  if tr<4:print("trial",tr,len(grown),"of",len(O),"missing",[(O[o][0],A[o]) for o in range(len(O))if o not in grown][:20],"components",len({root(i)for i in range(len(C))}),flush=True)
  if time.perf_counter()-st>80:break
 print('best',n,best,'of',len(O),'sec',time.perf_counter()-st,flush=True)
for n in map(int,sys.argv[1:] or ['4','5','6','7','8']):solve(n,60)
