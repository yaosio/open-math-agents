"""Exact necessary local 27-cell occupancy model; exploratory MILP max.
All published mixed-box capacities and perfect7/8 sibling bounds.
No Lyons assumptions.
"""
import itertools,numpy as np,sys
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import csr_matrix
P=list(itertools.product(range(3),repeat=3));nprefix=27;nv=216
mixed=[[1,1,1,3,9,18,38,111],[1,1,2,6,12,33,74],[1,2,4,9,22,54],[2,3,6,18,42]]
rows=[];lo=[];hi=[]
def add(x,l,u):
 r=np.zeros(nv);r[x]=1;rows.append(r);lo.append(l);hi.append(u)
def row(r,l,u):rows.append(r);lo.append(l);hi.append(u)
for i in range(27):
 for k in range(7):
  r=np.zeros(nv);r[i*8+k]=1;r[i*8+k+1]=-1;row(r,0,np.inf)
# Every subset choice of the three prefix coordinates gives a mixed box
# with 4 other ternary coordinates.
for masks in itertools.product(range(1,8),repeat=3):
 inds=[i for i,p in enumerate(P) if all(m>>a&1 for m,a in zip(masks,p))]
 b=sum(m.bit_count()==2 for m in masks);t=4+sum(m==7 for m in masks);cap=mixed[b][t]
 add([8*i+k for i in inds for k in range(8)],-np.inf,cap)
for i,p in enumerate(P):
 for j,q in enumerate(P):
  if sum(a!=b for a,b in zip(p,q))!=1:continue
  for t in (7,8):
   # if center n>=t, sibling <=9-t
   r=np.zeros(nv);r[i*8+t-1]=1;r[j*8+9-t]=1;row(r,-np.inf,1)
# Complete published (3,4,3) catalogues at sizes 38..42 all have
# binary corner occupancy <=6. Thus every binary cube containing >=7
# in a corner has total <=37.
for masks in itertools.product((3,5,6),repeat=3):
 inds=[i for i,p in enumerate(P) if all(m>>a&1 for m,a in zip(masks,p))]
 for i in inds:
  r=np.zeros(nv);r[[8*j+k for j in inds for k in range(8)]]=1;r[i*8+6]+=5
  row(r,-np.inf,42)
# All complete published (2,4,3) catalogues at sizes 19..22
# have each binary corner <=6. Hence a binary face containing a
# >=7 corner has total <=18 rather than the unconditional cap22.
for masks in itertools.product(range(1,7),repeat=3):
 if sorted(m.bit_count() for m in masks)!=[1,2,2]:continue
 inds=[i for i,p in enumerate(P) if all(m>>a&1 for m,a in zip(masks,p))]
 for i in inds:
  r=np.zeros(nv);r[[8*j+k for j in inds for k in range(8)]]=1;r[i*8+6]+=4
  row(r,-np.inf,22)
# Universal six-neighbor shell caps from the exact eleven-type atlas.
for i,p in enumerate(P):
 inds=[j for j,q in enumerate(P) if sum(a!=b for a,b in zip(p,q))==1]
 for t,cap in ((5,27),(6,23),(7,12),(8,6)):
  r=np.zeros(nv);r[[8*j+k for j in inds for k in range(8)]]=1
  r[8*i+t-1]+=48-cap;row(r,-np.inf,48)
# Global exact face rule: 3 corners >=6 and fourth >=4 impossible
for masks in itertools.product(range(1,7),repeat=3):
 if sorted(m.bit_count() for m in masks)!=[1,2,2]:continue
 inds=[i for i,p in enumerate(P) if all(m>>a&1 for m,a in zip(masks,p))]
 for i in inds:add([8*j+(3 if i==j else 5) for j in inds],-np.inf,3)
# Full-six closure: only one of four six-tail classes has any six-neighbor,
# exactly two; three mutually disjoint six-sets form a closed triple.
# Full-six graph components have degree<=2 and cyclic tail colors along
# simple paths. Any endpoints at path length divisible by3 must have
# prefix Hamming distance3. Degree threshold valid for >=6, since
# >=7 cannot itself be adjacent to >=6.
D=[[sum(a!=b for a,b in zip(p,q)) for q in P] for p in P]
N=[[j for j in range(27) if D[i][j]==1] for i in range(27)]
for i in range(27):
 for q in itertools.combinations(N[i],3):add([i*8+5]+[j*8+5 for j in q],-np.inf,3)
bad=set()
def paths(A):
 if len(A)-1 in (3,6,9) and D[A[0]][A[-1]]<3:
  bad.add(tuple(sorted(A)));return
 if len(A)>=10:return
 for j in N[A[-1]]:
  if j in A:continue
  # Any internal nonconsecutive adjacency would create degree>2,
  # except a cycle closing at root; path with chord already forbidden.
  if any(D[j][i]==1 for i in A[1:-1]):continue
  if len(A)>2 and D[j][A[-3]]<3: # new length3 subpath bad
   bad.add(tuple(sorted(A[-3:]+[j])));continue
  paths(A+[j])
for i in range(27):paths([i])
# Remove supersets for smaller stronger model.
S=[]
for q in sorted(bad,key=lambda x:(len(x),x)):
 if not any(set(x)<=set(q) for x in S):S.append(q)
for q in S:add([8*j+5 for j in q],-np.inf,len(q)-1)
print('full6 component minimal path cuts',len(S),{k:sum(len(q)==k for q in S) for k in (4,7,10)},flush=True)
# Any N>=100 code has single-symbol count >=26 from published mixed cap74.
for i in range(3):
 for a in range(3):add([8*j+k for j,p in enumerate(P) if p[i]==a for k in range(8)],26,38)
add(list(range(nv)),100,100)
import json,sys
R=json.load(open(sys.argv[1]));M=LinearConstraint(csr_matrix(np.array(rows)),np.array(lo),np.array(hi))
for x in R:
 if x['status']!='PASS_RELAXATION' or sum(len(c)==1 for c in x['components'])<3:continue
 m=x['mask'];sing=[c[0] for c in x['components'] if len(c)==1]
 l=np.zeros(nv);u=np.ones(nv)
 for i in range(27):
  if m>>i&1:
   l[8*i:8*i+6]=1
   if i not in sing:u[8*i+6:8*i+8]=0
  else:u[8*i+5:8*i+8]=0
 c=np.zeros(nv)
 for i in sing:c[8*i+6:8*i+8]=1
 r=milp(-c,integrality=np.ones(nv),bounds=Bounds(l,u),constraints=M,options={'time_limit':15})
 q=milp(c,integrality=np.ones(nv),bounds=Bounds(l,u),constraints=M,options={'time_limit':15})
 print('mask',m,'singles',sing,'max extras',r.status,None if r.fun is None else -r.fun,'min extras',q.status,q.fun,flush=True)
 vals=[]
 for i in sing:
  c=np.zeros(nv);c[8*i+6:8*i+8]=1
  r=milp(-c,integrality=np.ones(nv),bounds=Bounds(l,u),constraints=M,options={'time_limit':8})
  vals.append((i,r.status,None if r.fun is None else -r.fun))
 print('individual max extras',vals,flush=True)
