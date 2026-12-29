"""Exact CNF for double-cycle invariant 100-codes containing a normalized 7-word M-fiber.
CNF alone is equivalent to restricted target; optional redundant structural cuts proved in notes.
"""
import numpy as np,itertools as it,sys,pathlib
W=np.array(list(it.product(range(3),repeat=7)),dtype=np.int8);N=len(W);P=np.array([3**i for i in reversed(range(7))]);g=W[:,[1,2,0,4,5,3,6]]@P;D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2)
O=[tuple(sorted({i,g[i],g[g[i]]})) for i in range(N) if i==min(i,g[i],g[g[i]]) and (i==g[i] or D[i,g[i]]>=3)]
from cnf_counter import CNF
case=int(sys.argv[1]);f=int(sys.argv[2]);
if case==0:forced=[0] # normalize one fixed word; conditional on exclusion of all large nonconstant fibers
elif case==-1:forced=list(map(int,open("/tmp/a373-largeC.txt").read().splitlines()[0].split())) # 000 prefix normalized; seven invariant suffixes
else:
 line=open('/tmp/a373-largeM.txt').read().splitlines()[case-1];forced=sorted({x for t in [81+int(x) for x in line.split()] for x in (t,g[t],g[g[t]])})
S=[o for o in O if min(D[o[0],forced])>=3];C=CNF(len(S)); F0=sum(g[x]==x for x in forced); M0=(len(forced)-F0)//3;
for i,o in enumerate(S,1):
 for j,b in enumerate(S[:i-1],1):
  if min(D[o[0],list(b)])<3:C.add(-i,-j)
C.exact([i for i,o in enumerate(S,1) if len(o)==1],f-F0)
if len(sys.argv)>3 and sys.argv[3] in ('grouped','sym'):
 # Partition moving orbit variables by the cyclic type of their first triple. Count locally then sum unary thresholds.
 ps=list(it.product(range(3),repeat=3));rot=lambda a:a[1:]+a[:1];canon=lambda a:min(a,rot(a),rot(rot(a))); groups={p:[] for p in sorted({canon(p) for p in ps})}
 for i,o in enumerate(S,1):
  if len(o)==3:groups[canon(tuple(W[o[0],:3]))].append(i)
 indicators=[]
 for p,xs in groups.items():
  off=sum(canon(tuple(W[x,:3]))==p for x in forced)//3
  cap={1:2,2:(6 if case<=0 else 9),3:6}[len(set(p))]-off
  # Adjacent-to-forced-first-fiber bounds can reduce nonconstant types; constant moving is already zero there.
  if len(set(p))>1:
   for q in (tuple(W[x,:3]) for x in forced):
    k=sum(tuple(W[x,:3])==q for x in forced)
    if k>=7 and min(sum(a!=b for a,b in zip(p,r)) for r in (q,rot(q),rot(rot(q))))==1:cap=min(cap,9-k-off)
  C.atmost(xs,cap); indicators.extend(C.count(xs,j) for j in range(1,min(cap,len(xs))+1))
 C.exact(indicators,(100-f)//3-M0)
else:C.exact([i for i,o in enumerate(S,1) if len(o)==3],(100-f)//3-M0)
for axis in (0,3):
 ps=list(it.product(range(3),repeat=3));rot=lambda a:a[1:]+a[:1];reps=sorted({min(p,rot(p),rot(rot(p))) for p in ps});
 counts={};offs={}
 for p in reps:
  counts[p]=[i for i,o in enumerate(S,1) for x in o if tuple(W[x,axis:axis+3])==p];offs[p]=sum(tuple(W[x,axis:axis+3])==p for x in forced)
  if len(set(p))==3 or (case<=0 and len(set(p))==2):C.atmost(counts[p],6-offs[p])
 for p,q in it.combinations(reps,2):
  if min(sum(a!=b for a,b in zip(p,r)) for r in (q,rot(q),rot(rot(q))))!=1:continue
  for a in range(7,10):
   C.add(-C.count(counts[p],a-offs[p]),-C.count(counts[q],10-a-offs[q])); C.add(-C.count(counts[q],a-offs[q]),-C.count(counts[p],10-a-offs[p]))
# Lex leaders under isometries fixing normalized word 0, for the residual only. Every orbit has a lex-max member.
if len(sys.argv)>3 and sys.argv[3]=='sym':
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
if len(sys.argv)>3 and sys.argv[3]=='balanced':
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
p=f'/tmp/a373-largeM-{case}-{f}'+('-'+sys.argv[3] if len(sys.argv)>3 else '')+'.cnf';C.dump(p);print(case,f,'vars',C.n,'clauses',len(C.C),'vertices',len(S),flush=True)
