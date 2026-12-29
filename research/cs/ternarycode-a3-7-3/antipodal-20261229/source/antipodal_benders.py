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
from cnf_counter import CNF
from itertools import combinations
# slots within one support: canonical sign 0 at first coordinate. 
# Selected slots packed from the front and lex sorted; all sign variables are Boolean.
m=int(sys.argv[2]) if len(sys.argv)>2 else 3
C=CNF(0)
slots=[];un=[]
anchor=(1<<m)-1
for s in keys:
  p=[i for i in range(7) if s>>i&1];w=len(p);cap=caps[(w,w,w)] if w>=m else 0
  if s==anchor:cap=1  # weight3/4 support at most one.
  ss=[]
  for j in range(cap):
   x=C.var();sign={i:(-C.true if i==p[0] else C.var()) for i in p}
   slots.append((s,x,sign));ss.append((x,sign))
   if s==anchor:
    C.add(x)
    for v in sign.values():C.add(-v)
  for (x,a),(y,b) in zip(ss,ss[1:]):
   C.add(-y,x)
   e=y
   for i in p:
    if a[i]==b[i]:continue
    # lex a<=b, condition on both selected.
    C.add(-e,-a[i],b[i]);z=C.var()
    C.add(-z,e);C.add(-z,-a[i],b[i]);C.add(-z,a[i],-b[i])
    C.add(-e,-a[i],-b[i],z);C.add(-e,a[i],b[i],z);e=z
   C.add(-e) # strict sorting: distinct sign assignments
  un.append([x for x,_ in ss])
# Selected sign configurations must satisfy pairwise distance to both signs.
paircnt=0
for (s,x,a),(t,y,b) in combinations(slots,2):
 d=(s^t).bit_count()
 if d>=3:continue
 k=3-d;isect=[i for i in a if i in b]
 if len(isect)<2*k:C.add(-x,-y);continue
 v=[]
 for i in isect:
  A,B=a[i],b[i]
  if A==B:v.append(-C.true)
  elif A==-C.true:v.append(B)
  elif B==-C.true:v.append(A)
  else:
   z=C.var();C.add(-A,-B,-z);C.add(A,B,-z);C.add(-A,B,z);C.add(A,-B,z);v.append(z)
 # at least k differences and k matches across shared signs.
 # all subsets of overlap of size L-k+1 must contain a 1 and a 0.
 for sub in combinations(v,len(v)-k+1):
  C.add(-x,-y,*sub);C.add(-x,-y,*[-z for z in sub])
 paircnt+=1
# Split sign geometry from occupancy using the same slot variables.
# A sign-only solve assumes selected positive slots, permitting all others false.
import json
base=f"/tmp/a373-benders-{mode}-{m}"
C.dump(base+".sign.cnf")
with open(base+".slots","w") as f:json.dump(slots,f)
# Master requires occupancy prefix; all signs are deliberately unconstrained.
C.C=[[C.true]]
for ss in un:
 for x,y in zip(ss,ss[1:]):C.add(-y,x)
C.add(un[keys.index(anchor)][0])
# Group occupancy and all exact support necessary cuts.
C.exact_groups(un,50)
C.atmost([x for (s,x,_) in slots if s.bit_count()==3],13)
C.atmost([x for (s,x,_) in slots if s.bit_count()==4],29)
seen={}
for row,b in zip(AA,rr):
 coeff=tuple(int(v) for v in row)
 if sum(coeff[i]*len(un[i]) for i in range(len(un)))<=b:continue
 if coeff in seen:seen[coeff]=min(seen[coeff],int(b))
 else:seen[coeff]=int(b)
for coeff,b in seen.items():
 xs=[x for i,v in enumerate(coeff) for x in un[i] for _ in range(v)]
 # Prefer exact direct covers of the unary support-count vectors if small.
 # Every violating count vector dominates some vector just above the capacity.
 # Each clause negates one threshold from each positive count, not each sign variable.
 covered=[]; groups=[(v,un[i]) for i,v in enumerate(coeff) if v and un[i]]
 def minimal(j,total,tup):
  if len(covered)>1000:return
  if total>b:
   if all(total-w<=b for w,x in tup):covered.append([-x for w,x in tup])
   return
  if j==len(groups):return
  if total+sum(v*len(u) for v,u in groups[j:])<=b:return
  w,u=groups[j]
  minimal(j+1,total,tup)
  for n,x in enumerate(u,1):
   minimal(j+1,total+w*n,tup+[(w,x)])
   if total+w*n>b:break
 minimal(0,0,[])
 if len(covered)<=1000 and len(covered)<len(xs)*(min(b+1,len(xs)-b)+1)*2:
  for cl in covered:C.add(*cl)
 else:
  if len(xs)-b<b+1:C.add(C.count([-x for x in xs],len(xs)-b))
  else:C.atmost(xs,b)
# Topological parity cut: a closed odd triangle complex cannot carry compatible signs.
# Generate with antipodal_triangles.py; every support has one slot.
if m==3:
 for line in open('/tmp/a373-odd-triangle-cycles.txt'):
  C.add(*[-un[keys.index(int(s))][0] for s in line.split()])
# Lex leaders on support multiplicities under coordinate permutations fixing the anchor.
keyidx={s:i for i,s in enumerate(keys)}
for i in range(6):
 if i==m-1:continue
 p=[]
 for s in keys:
  t=s if ((s>>i)^(s>>(i+1)))&1==0 else s^(3<<i)
  p.append(keyidx[t])
 e=C.true
 for j,k in enumerate(p):
  for a,b in zip(un[j],un[k]):
   if a==b:continue
   C.add(-e,a,-b);z=C.var();C.add(-z,e);C.add(-z,-a,b);C.add(-z,a,-b);C.add(-e,-a,-b,z);C.add(-e,a,b,z);e=z
fn=base+'.master.cnf'
C.dump(fn)
import json
with open(fn+'.slots','w') as f:json.dump(slots,f)
print('mode',mode,'anchor weight',m,'slots',len(slots),'sign-pair checks',paircnt,'nontrivial cuts',len(seen),'vars',C.n,'clauses',len(C.C),flush=True)
