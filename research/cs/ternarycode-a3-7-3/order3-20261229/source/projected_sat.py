"""Conditional residual solver: all nonconstant fibers <=6, after 18 large-M certificates and D-fiber theorem.
Use projected selection variables and tail color lists, instead of repeated colored orbit conflicts.
"""
import numpy as np,itertools as it,sys
W=np.array(list(it.product(range(3),repeat=7)),dtype=np.int8);N=len(W);P=np.array([3**i for i in reversed(range(7))]);g=W[:,[1,2,0,4,5,3,6]]@P;D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2)
O=[tuple(sorted({i,g[i],g[g[i]]})) for i in range(N) if i==min(i,g[i],g[g[i]]) and (i==g[i] or D[i,g[i]]>=3)]
from cnf_counter import CNF
f=int(sys.argv[1]); F=[0];S=[o for o in O if min(D[o[0],F])>=3]; groups={}
for i,o in enumerate(S,1):groups.setdefault(tuple(x//3 for x in o),[]).append(i)
Q=list(groups);C=CNF(len(S)); sel={q:C.var() for q in Q}; cmap={q:{S[i-1][0]%3:i for i in groups[q]} for q in Q}
for q in Q:
 xs=groups[q];s=sel[q];C.add(-s,*xs)
 for x in xs:C.add(-x,s)
 for a,b in it.combinations(xs,2):C.add(-a,-b)
for i,q in enumerate(Q):
 for r in Q[:i]:
  d=min(sum(W[3*q[0],:6]!=W[3*y,:6]) for y in r)
  if d<2:C.add(-sel[q],-sel[r])
  elif d==2:
   for c in cmap[q].keys()&cmap[r].keys():C.add(-cmap[q][c],-cmap[r][c])
C.exact([sel[q] for q in Q if len(q)==1],f-1)
ps=list(it.product(range(3),repeat=3));rot=lambda a:a[1:]+a[:1];canon=lambda a:min(a,rot(a),rot(rot(a)));reps=sorted({canon(p) for p in ps});indicators=[];unary=[]
for p in reps:
 xs=[sel[q] for q in Q if len(q)==3 and canon(tuple(W[3*q[0],:3]))==p]; cap=2 if len(set(p))==1 else 6;C.atmost(xs,cap);part=[C.count(xs,j) for j in range(1,min(cap,len(xs))+1)];indicators.extend(part);unary.append(part)
if len(sys.argv)>2 and sys.argv[2]=="totalizer":C.exact_groups(unary,(100-f)//3)
else:C.exact(indicators,(100-f)//3)
for axis in (0,3):
 counts={}; offs={}
 for p in reps:
  counts[p]=[sel[q] for q in Q for v in q if tuple(W[3*v,axis:axis+3])==p];offs[p]=int(tuple(W[0,axis:axis+3])==p)
  if len(set(p))>=2:C.atmost(counts[p],6)
 # Coordinate and same-triple pair section constraints using existing unary fiber counts, never thousands of word variables.
 if len(sys.argv)>2 and sys.argv[2]=='balance':
  for k,limit,lower in ((1,37,30),(2,18,0)):
   for value in it.product(range(3),repeat=k):
    inds=[]
    for p in reps:
     orp={p,rot(p),rot(rot(p))};mult=sum(tuple(q[:k])==value for q in orp)
     if not mult:continue
     # complete fiber size including the normalized fixed word
     for t in range(1,(9 if len(orp)==1 else 6)+1):inds.extend([C.count(counts[p],t-offs[p])]*mult)
    C.atmost(inds,limit);C.add(C.count(inds,lower))
 for p,q in it.combinations(reps,2):
  if min(sum(a!=b for a,b in zip(p,r)) for r in (q,rot(q),rot(rot(q))))!=1:continue
  for a in range(7,10):
   C.add(-C.count(counts[p],a-offs[p]),-C.count(counts[q],10-a-offs[q]));C.add(-C.count(counts[q],a-offs[q]),-C.count(counts[p],10-a-offs[p]))
# Lex leaders on the projected selection vector for generator isometries, preserving the normalized fixed word.
gens=[]
for axis in (0,3):
 J=W.copy();sl=slice(axis,axis+3);J[:,sl]=np.where(J[:,sl]==0,0,3-J[:,sl]);gens.append((J@P)//3)
gens.extend([(W[:,[1,2,0,3,4,5,6]]@P)//3,(W[:,[3,4,5,0,1,2,6]]@P)//3,(W[:,[0,2,1,3,5,4,6]]@P)//3])
for G in gens:
 perm=[sel[tuple(sorted(int(G[3*x]) for x in q))] for q in Q];assert set(perm)==set(sel.values());e=C.true
 for x,y in zip(sel.values(),perm):
  if x==y:continue
  C.add(-e,x,-y);z=C.var();C.add(-z,e);C.add(-z,-x,y);C.add(-z,x,-y);C.add(-e,-x,-y,z);C.add(-e,x,y,z);e=z
for y in range(N):
 if g[y]!=y or y==0:continue
 xs=[i for i,o in enumerate(S,1) if len(o)==3 and D[y,o[0]]<=2];C.atmost(xs,(7-(D[y,0]<=2))//3)
fn=f'/tmp/a373-projected-{f}'+('-'+sys.argv[2] if len(sys.argv)>2 else '')+'.cnf';C.dump(fn);print(f,'vars',C.n,'clauses',len(C.C),'projected',len(Q),'colored',len(S),flush=True)
