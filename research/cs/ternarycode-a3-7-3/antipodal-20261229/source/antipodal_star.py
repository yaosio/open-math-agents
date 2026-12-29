import numpy as np,itertools as I
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,coo_matrix
W=np.array([x for x in I.product(range(3),repeat=7) if x>tuple((-v)%3 for v in x) and sum(v!=0 for v in x)>=3],dtype=np.int8)
N=len(W); neg=(-W)%3
D=np.count_nonzero(W[:,None]!=W[None,:],axis=-1); E=np.count_nonzero(W[:,None]!=neg[None,:],axis=-1)
ok=(D>=3)&(E>=3)
S=np.sum((W!=0)*(1<<np.arange(7)),axis=1)
groups={int(s):np.flatnonzero(S==s) for s in np.unique(S)}
def maxclique(ids):
 adj=[sum(1<<int(i) for i in np.flatnonzero(ok[v,ids])) for v in ids]
 best=0
 def rec(P,n):
  nonlocal best
  if not P:best=max(best,n);return
  order=[];color=[];c=0;Q=P
  while Q:
   c+=1;A=Q
   while A:
    b=A&-A;v=b.bit_length()-1;order.append(v);color.append(c);Q^=b;A&=~(b|adj[v])
  for v,c in reversed(list(zip(order,color))):
   if n+c<=best:return
   rec(P&adj[v],n+1);P&=~(1<<v)
 rec((1<<len(ids))-1,0);return best
# exact pair support caps depend on three integer weights
caps={}; rows=[]; rhs=[]
keys=list(groups)
for i,s in enumerate(keys):
 w=s.bit_count()
 k=(w,w,w)
 if k not in caps:caps[k]=maxclique(groups[s])
 rows.append([i]);rhs.append(caps[k])
 for j,t in enumerate(keys[:i]):
  k=tuple(sorted([w,t.bit_count()]))+((s&t).bit_count(),)
  if k not in caps:caps[k]=maxclique(np.r_[groups[s],groups[t]])
  a=caps[(w,w,w)] if (w,w,w) in caps else maxclique(groups[s]);b=caps[(t.bit_count(),)*3]
  if caps[k]<a+b:rows.append([i,j]);rhs.append(caps[k])
print('orbits',N,'groups',len(groups),'caps',caps,'cuts',len(rows),flush=True)
A=np.zeros((len(rows),len(keys)))
for i,row in enumerate(rows):A[i,row]=1
# Conditional antipodal construction. Each chosen orbit is {w,-w}.
# Orbit support cylinders: exact small restricted maxima, or conservative published mixed-code caps.
def add_cut(row,cap):
 row=np.array(row,dtype=int)
 if row.any():RA.append(row);RU.append(cap)
RA=[];RU=[]
for t in range(1,128):
 ar=np.zeros(len(keys),dtype=int)
 for i,s in enumerate(keys):
  if s==t:ar[i]=s.bit_count()+1
  elif (s^t).bit_count()==1:ar[i]=1 if s.bit_count()>t.bit_count() else 2
 add_cut(ar,2**(t.bit_count()-1))
for free in range(1,128):
 n=free.bit_count()
 if n not in [2,3,4,5,6]:continue
 k={2:1,3:3,4:9,5:18,6:38}[n]; fixed=127^free
 for t in range(128):
  if t&fixed!=t:continue
  add_cut([int(s&fixed==t) for s in keys],k*2**(t.bit_count()-1) if t else k//2)
mixed={(1,2):1,(1,3):3,(1,4):5,(1,5):16,
       (2,1):1,(2,2):2,(2,3):4,(2,4):11,(2,5):27,
       (3,1):1,(3,2):3,(3,3):7,(3,4):21,
       (4,1):2,(4,2):5,(4,3):14,(5,1):3,(5,2):10,(6,1):8}
mixed.update({(m,0):caps[(m,m,m)] for m in range(3,8)})
for t in range(1,128):
 m=t.bit_count()
 for z in range(128):
  if z&t:continue
  n=7-m-z.bit_count()
  bound=mixed.get((m,n))
  if bound is None:continue
  add_cut([int(s&t==t and not s&z) for s in keys],bound)
# Coordinate balance from published 38 shortening bound alone.
# Optionally apply Cameron-Lyons's stronger board result (not independently rechecked here).
import sys
mode=sys.argv[1] if len(sys.argv)>1 else 'base'
lo,hi=(32,35) if 'board' in mode else (31,38)
for i in range(7):
 ar=np.array([int(s>>i&1) for s in keys])
 add_cut(ar,hi);add_cut(1-ar,50-lo)
AA=np.vstack([A,np.array(RA)]);rr=np.r_[rhs,RU]
r=linprog(-np.ones(len(keys)),A_ub=AA,b_ub=rr,bounds=(0,None),method='highs')
print('support LP',-r.fun,flush=True)
if mode=='lp':quit()
from cnf_counter import CNF
# Two canonical cases: min weight3 or min weight4 (>=5 impossible: 21+2*7+8<50).
# Canonical four faces of a selected all-nonzero five-support, from exact matching catalogue.
anchors=['1111100','0112200','1021200','1202100','1210200']
ai=[]
for w in anchors:
 v=np.array(list(map(int,w))); choices=np.flatnonzero(np.all(W==v,axis=1)|np.all(neg==v,axis=1));assert len(choices)==1;ai.append(int(choices[0]))
assert all(ok[i,j] for i,j in I.combinations(ai,2))
ids=np.r_[ai,np.flatnonzero(np.all(ok[ai],axis=0))]
m=4
V=W[ids];mat=ok[np.ix_(ids,ids)]
C=CNF(len(ids));
for j in range(len(ai)):C.add(j+1)
for i in range(len(ids)):
 for j in range(i):
  if not mat[i,j]:C.add(-i-1,-j-1)
# New conditional within-support caps check exact small cliques on anchor-filtered graph.
un=[]
for s in keys:
 arr=np.flatnonzero(S[ids]==s);xs=(arr+1).tolist()
 cap=maxclique(ids[arr]) if len(arr) else 0
 C.atmost(xs,cap)
 un.append([C.count(xs,j) for j in range(1,cap+1)])
C.exact_groups(un,50)
C.atmost([x for i,s in enumerate(keys) if s.bit_count()==3 for x in un[i]],13)
C.atmost([x for i,s in enumerate(keys) if s.bit_count()==4 for x in un[i]],29)
# All cylinder and packing cuts are on grouped thresholds, not 1,044 orbit variables.
seen={}
for row,b in zip(AA,rr):
 coeff=tuple(int(v) for v in row)
 if sum(coeff[i]*len(un[i]) for i in range(len(un)))<=b:continue
 if coeff in seen:seen[coeff]=min(seen[coeff],int(b))
 else:seen[coeff]=int(b)
for coeff,b in seen.items():
 xs=[x for i,v in enumerate(coeff) for x in un[i] for _ in range(v)]
 C.atmost(xs,b)
# No lex restrictions unless they preserve the whole five-orbit anchor.
# Coordinate permutations of the other two positions and sign reversals there do.
lookup={tuple(v):i+1 for i,v in enumerate(V)}
def ix(v):
 v=tuple(v);return lookup.get(v,lookup.get(tuple((-x)%3 for x in v)))
gens=[]
p=[0,1,2,3,4,6,5];gens.append([ix(v[p]) for v in V])
for i in (5,6):
 def flip(v):
  a=v.copy();a[i]=(-a[i])%3;return a
 gens.append([ix(flip(v)) for v in V])
for p in gens:
 assert None not in p and len(set(p))==len(V)
 e=C.true
 for i,j in enumerate(p,1):
  if i==j:continue
  C.add(-e,i,-j);z=C.var();C.add(-z,e);C.add(-z,-i,j);C.add(-z,i,-j);C.add(-e,-i,-j,z);C.add(-e,i,j,z);e=z
fn=f'/tmp/a373-antipodal-star-{mode}.cnf'
C.dump(fn)
with open(fn+'.words','w') as f:f.write('\n'.join(''.join(map(str,v)) for v in V)+'\n')
print('mode',mode,'anchor weight',m,'remaining orbits',len(V),'group threshold count',sum(map(len,un)),'nontrivial cuts',len(seen),'vars',C.n,'clauses',len(C.C),flush=True)
