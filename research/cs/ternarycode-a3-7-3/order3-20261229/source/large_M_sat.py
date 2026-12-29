"""Exact CNF for double-cycle invariant 100-codes containing a normalized 7-word M-fiber.
CNF alone is equivalent to restricted target; optional redundant structural cuts proved in notes.
"""
import numpy as np,itertools as it,sys,pathlib
W=np.array(list(it.product(range(3),repeat=7)),dtype=np.int8);N=len(W);P=np.array([3**i for i in reversed(range(7))]);g=W[:,[1,2,0,4,5,3,6]]@P;D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2)
O=[tuple(sorted({i,g[i],g[g[i]]})) for i in range(N) if i==min(i,g[i],g[g[i]]) and (i==g[i] or D[i,g[i]]>=3)]
from cnf_counter import CNF
oreps=np.array([o[0] for o in O]);oconf=np.stack([D[oreps[:,None],np.array(o)[None,:]].min(axis=1)<3 for o in O],axis=1)
local_cache={}
def generate(case,f,mode=""):

 if case==0:forced=[0] # normalize one fixed word; conditional on exclusion of all large nonconstant fibers
 elif case>=300:
  line=open('/tmp/a373-MMpairs.txt').read().splitlines()[case-301];forced=sorted({x for t in [81+int(x) for x in line.split()] for x in (t,g[t],g[g[t]])})
 elif case>=100:
  kind='D' if case>=200 else 'M';i=case%100-1;pre=405 if kind=='D' else 81;line=open('/tmp/a373-six'+kind+'.txt').read().splitlines()[i];forced=sorted({x for t in [pre+int(x) for x in line.split()] for x in (t,g[t],g[g[t]])})
 elif case==-1:forced=list(map(int,open("/tmp/a373-largeC.txt").read().splitlines()[0].split())) # 000 prefix normalized; seven invariant suffixes
 else:
  line=open('/tmp/a373-largeM.txt').read().splitlines()[case-1];forced=sorted({x for t in [81+int(x) for x in line.split()] for x in (t,g[t],g[g[t]])})
 indices=np.flatnonzero(D[oreps[:,None],np.array(forced)[None,:]].min(axis=1)>=3);S=[O[i] for i in indices];C=CNF(len(S)); F0=sum(g[x]==x for x in forced); M0=(len(forced)-F0)//3;
 for i,j in np.argwhere(np.tril(oconf[np.ix_(indices,indices)],k=-1)):
  C.add(-int(i+1),-int(j+1))
 C.exact([i for i,o in enumerate(S,1) if len(o)==1],f-F0)
 if mode in ('grouped','sym','totalizer','holes','adjcap','localcap') or mode.startswith('adjcap-d2-'):
  # Partition moving orbit variables by the cyclic type of their first triple. Count locally then sum unary thresholds.
  ps=list(it.product(range(3),repeat=3));rot=lambda a:a[1:]+a[:1];canon=lambda a:min(a,rot(a),rot(rot(a))); groups={p:[] for p in sorted({canon(p) for p in ps})}
  for i,o in enumerate(S,1):
   if len(o)==3:groups[canon(tuple(W[o[0],:3]))].append(i)
  adjacent_cap=6
  if mode.startswith('adjcap') or mode=='localcap':
   assert 200<=case<300
   H=[i for i in range(81) if min(D[405+i,[x for x in forced if x//81==5]])>=2]
   Hm=[sum(1<<j for j,y in enumerate(H) if D[405+x,405+y]>=3) for x in H];best=0
   def mc(P,d):
    nonlocal best
    best=max(best,d)
    while P:
     if d+P.bit_count()<=best:return
     x=P&-P;P-=x;mc(P&Hm[x.bit_length()-1],d+1)
   mc((1<<len(H))-1,0);adjacent_cap=best
  indicators=[]; unary=[]
  for p,xs in groups.items():
   off=sum(canon(tuple(W[x,:3]))==p for x in forced)//3
   cap={1:2,2:(adjacent_cap if mode.startswith("adjcap") or mode=="localcap" else (6 if case<=0 or case>=100 else 9)),3:6}[len(set(p))]-off
   # Adjacent-to-forced-first-fiber bounds can reduce nonconstant types; constant moving is already zero there.
   if len(set(p))>1:
    for q in (tuple(W[x,:3]) for x in forced):
     k=sum(tuple(W[x,:3])==q for x in forced)
     if k>=7 and min(sum(a!=b for a,b in zip(p,r)) for r in (q,rot(q),rot(rot(q))))==1:cap=min(cap,9-k-off)
   if mode.startswith('adjcap-d2-') and p==(0,2,1):C.exact(xs,int(mode.rsplit('-',1)[1]))
   C.atmost(xs,cap); part=[C.count(xs,j) for j in range(1,min(cap,len(xs))+1)];
   if mode!="holes" or len(set(p))!=2:indicators.extend(part);unary.append(part)
  if mode=="holes":
   assert 200<=case<300; hs={}
   for i,o in enumerate(S,1):
    if len(o)!=3 or len(set(W[o[0],:3]))!=2:continue
    near=[x for x in o if sum(W[x,:3]!=[0,1,2])==1];assert len(near)==1
    hs.setdefault(int(near[0]%81),[]).append(i)
   assert len(hs)<=27
   H=[]
   for xs in hs.values():
    assert all(oconf[indices[i-1],indices[j-1]] for i,j in it.combinations(xs,2));z=C.var();C.add(-z,*xs)
    for x in xs:C.add(-x,z)
    H.append(z)
   unary.append([C.count(H,j) for j in range(1,len(H)+1)])
   C.exact_groups(unary,(100-f)//3-M0)
  elif mode=="totalizer":C.exact_groups(unary,(100-f)//3-M0)
  else:C.exact(indicators,(100-f)//3-M0)
 else:C.exact([i for i,o in enumerate(S,1) if len(o)==3],(100-f)//3-M0)
 for axis in (0,3):
  ps=list(it.product(range(3),repeat=3));rot=lambda a:a[1:]+a[:1];reps=sorted({min(p,rot(p),rot(rot(p))) for p in ps});
  counts={};offs={}
  for p in reps:
   counts[p]=[i for i,o in enumerate(S,1) for x in o if tuple(W[x,axis:axis+3])==p];offs[p]=sum(tuple(W[x,axis:axis+3])==p for x in forced)
   if len(set(p))==3 or ((case<=0 or case>=100) and len(set(p))==2):C.atmost(counts[p],6-offs[p])
  if mode=='localcap':
   # Exact orbit-compatible clique bounds for single and paired nonconstant fibers.
   bounds={}; verified=[]
   def verify_cut(xs,b):
    # Independent decision search: rebuild graph by checking EVERY pair of orbit members.
    n=len(xs); G=[]
    for i,x in enumerate(xs):
     G.append(sum(1<<j for j,y in enumerate(xs) if i!=j and all(D[a,z]>=3 for a in S[x-1] for z in S[y-1])))
    def search(P,k):
     if k<=0:return True
     if P.bit_count()<k:return False
     # iteratively remove vertices incapable of belonging to a k-clique
     while True:
      q=P;bad=0;iv=[]
      while q:
       z=q&-q;q-=z;v=z.bit_length()-1;d=(P&G[v]).bit_count()
       if d<k-1:bad|=z
       else:iv.append((d,v))
      if not bad:break
      P&=~bad
      if P.bit_count()<k:return False
     if k==1:return bool(P)
     # use an independently ordered color upper bound on the remaining graph
     order=sorted(iv,reverse=True);colors=[]
     for _,v in order:
      for j,c in enumerate(colors):
       if not(c&G[v]):colors[j]|=1<<v;break
      else:colors.append(1<<v)
     if len(colors)<k:return False
     _,v=min(iv);return search(P&G[v],k-1) or search(P&~(1<<v),k)
    assert not search((1<<n)-1,b+1),(case,axis,xs,b);verified.append((n,b))
   def maxclique(xs,upper):
    n=len(xs); adj=[]
    for i,a in enumerate(xs):adj.append(sum(1<<j for j,b in enumerate(xs) if j!=i and not oconf[indices[a-1],indices[b-1]]))
    best=0
    def dfs(P,d):
     nonlocal best
     if d>best:best=d
     if best>=upper:return
     order=[];colors=[];q=P;nb=0
     while q:
      nb+=1;r=q
      while r:
       z=r&-r;v=z.bit_length()-1;q-=z;r-=z;r&=~adj[v];order.append(v);colors.append(nb)
     for v,c in reversed(list(zip(order,colors))):
      if best>=upper or d+c<=best:return
      dfs(P&adj[v],d+1);P&=~(1<<v)
    dfs((1<<n)-1,0);return best
   non=[p for p in reps if len(set(p))>1]
   for p in non:
    xs=counts[p]; upper=min(len(xs),6-offs[p])
    if axis==0 and len(set(p))==2:upper=min(upper,adjacent_cap-offs[p])
    if upper<0:upper=0
    key=(case,axis,tuple(xs),upper); b=local_cache.get(key)
    if b is None:
     b=maxclique(xs,upper)
     if b<upper:verify_cut(xs,b)
     local_cache[key]=b
    bounds[p]=b;C.atmost(xs,b)
   for p,q in it.combinations(non,2):
    upper=bounds[p]+bounds[q];xs=counts[p]+counts[q]
    if len(xs)>65 or upper==0:continue
    key=(case,axis,tuple(xs),upper); b=local_cache.get(key)
    if b is None:
     b=maxclique(xs,upper)
     if b<upper:verify_cut(xs,b)
     local_cache[key]=b
    if b<upper:C.atmost(xs,b)
   print("local tightened independently verified",case,axis,len(verified),flush=True)
  for p,q in it.combinations(reps,2):
   if min(sum(a!=b for a,b in zip(p,r)) for r in (q,rot(q),rot(rot(q))))!=1:continue
   for a in range(7,10):
    C.add(-C.count(counts[p],a-offs[p]),-C.count(counts[q],10-a-offs[q])); C.add(-C.count(counts[q],a-offs[q]),-C.count(counts[p],10-a-offs[p]))
 # Lex leaders under isometries fixing normalized word 0, for the residual only. Every orbit has a lex-max member.
 if mode=='sym':
  assert case==0
  vv={o:i for i,o in enumerate(S,1)}
  gens=[]
  for axis in (0,3,6):
   J=W.copy(); sl=slice(axis,axis+3 if axis<6 else 7);J[:,sl]=np.where(J[:,sl]==0,0,3-J[:,sl]); gens.append(J@P)
  gens.extend([W[:,[1,2,0,3,4,5,6]]@P,W[:,[3,4,5,0,1,2,6]]@P,W[:,[0,2,1,3,5,4,6]]@P])
  for G in gens:
   perm=[vv[tuple(sorted(int(G[x]) for x in o))] for o in S];assert sorted(perm)==list(range(1,len(S)+1)); e=C.true
   for x,y in enumerate(perm,1):
    if x==y:continue
    C.add(-e,x,-y);z=C.var();C.add(-z,e);C.add(-z,-x,y);C.add(-z,x,-y);C.add(-e,-x,-y,z);C.add(-e,x,y,z);e=z
 # Known published shortening bounds A3(6,3)<=38, A3(5,3)<=18. Group equivalent sections under g via duplicate lists.
 if mode=='balanced':
  seen=set()
  for m,cap in ((1,38),(2,18)):
   for I in it.combinations(range(7),m):
    for p in it.product(range(3),repeat=m):
     xs=tuple(i for i,o in enumerate(S,1) for x in o if all(W[x,j]==a for j,a in zip(I,p)))
     off=sum(all(W[x,j]==a for j,a in zip(I,p)) for x in forced); key=(xs,cap-off)
     if key in seen:continue
     seen.add(key); C.atmost(xs,cap-off)
     if m==1:C.add(C.count(xs,24-off))
 # Radius-2 fixed center bound: if a fixed center isn't selected, no more than two moving orbits can contribute.
 for y in range(N):
  if g[y]!=y or y in forced:continue
  v=[]
  for i,o in enumerate(S,1):
   if len(o)==3 and D[y,o[0]]<=2:v.append(i)
  m=sum(D[y,x]<=2 for x in forced);C.atmost(v,(7-m)//3)
 p=f'/tmp/a373-largeM-{case}-{f}'+('-'+mode if mode else '')+'.cnf';C.dump(p);print(case,f,'vars',C.n,'clauses',len(C.C),'vertices',len(S),flush=True)
 return p

if __name__=="__main__":generate(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3] if len(sys.argv)>3 else "")
