from itertools import combinations
import numpy as np
from scipy.optimize import linprog,milp,LinearConstraint,Bounds
keys=[s for s in range(128) if s.bit_count()>=3]
caps={3:2,4:2,5:4,6:8,7:16}
rows=[];rhs=[]
def add(row,b):
 row=np.array(row,int)
 if row.any():rows.append(row);rhs.append(b)
for t in range(1,128):
 add([t.bit_count()+1 if s==t else 1 if (s^t).bit_count()==1 and s.bit_count()>t.bit_count() else 2 if (s^t).bit_count()==1 else 0 for s in keys],2**t.bit_count())
for free in range(1,128):
 n=free.bit_count()
 if n not in [2,3,4,5,6]:continue
 k={2:1,3:3,4:9,5:18,6:38}[n];fixed=127^free
 for t in range(128):
  if t&fixed!=t:continue
  add([int(s&fixed==t) for s in keys],k*2**t.bit_count()-int(t==0))
# mixed upper bounds from published classification (no new board claims).
mixed={(1,2):2,(1,3):6,(1,4):12,(1,5):33,(1,6):76,
       (2,1):2,(2,2):4,(2,3):9,(2,4):22,(2,5):52,
       (3,1):3,(3,2):6,(3,3):18,(3,4):42,
       (4,1):6,(4,2):12,(4,3):28,(5,1):8,(5,2):22,(6,1):16}
import sys
mode=sys.argv[1] if len(sys.argv)>1 else "board"
if mode!="board":mixed[2,5]=54
mixed.update({(w,0):v for w,v in caps.items()})
for t in range(1,128):
 m=t.bit_count()
 for z in range(128):
  if z&t:continue
  n=7-m-z.bit_count();bound=mixed.get((m,n))
  if bound is None:continue
  add([int(s&t==t and not s&z) for s in keys],bound)
# Conditional new board: every symbol slice <=37, >=30; nonzero orbit count 63..70 because zero in C.
# Use published 38 bound for conservative 62..76.
import sys
mode=sys.argv[1] if len(sys.argv)>1 else "board"
lo,hi=(63,70) if mode=="board" else (62,76)
if mode!="board":mixed[2,5]=54
for i in range(7):
 ar=np.array([int(s>>i&1) for s in keys])
 add(ar,hi);add(1-ar,99-lo)
# high degree anchor: >=14 weight3 neighbors
add([int(s.bit_count()!=3) for s in keys],85)
AA=np.array(rows);BB=np.array(rhs)
r=linprog(-np.ones(len(keys)),A_ub=AA,b_ub=BB,bounds=[(0,caps[s.bit_count()]) for s in keys],method='highs')
print('unrestricted support LP',-r.fun,'weight histogram',[sum(r.x[i] for i,s in enumerate(keys) if s.bit_count()==k) for k in range(3,8)],'cuts',len(rows),flush=True)
from cnf_counter import CNF
import json
from math import comb
C=CNF(0);slots=[];un=[]
anchor=7
for s in keys:
 p=[i for i in range(7) if s>>i&1];ss=[]
 for j in range(caps[len(p)]):
  x=C.var();sg={i:C.var() for i in p};slots.append((s,x,sg));ss.append((x,sg))
  if s==anchor and j==0:
   C.add(x)
   for v in sg.values():C.add(-v)
 for (x,a),(y,b) in zip(ss,ss[1:]):
  C.add(-y,x);e=y
  for i in p:
   C.add(-e,-a[i],b[i]);z=C.var();C.add(-z,e);C.add(-z,-a[i],b[i]);C.add(-z,a[i],-b[i]);C.add(-e,-a[i],-b[i],z);C.add(-e,a[i],b[i],z);e=z
  C.add(-e)
 un.append([x for x,_ in ss])
paircnt=0
for (s,x,a),(t,y,b) in combinations(slots,2):
 d=(s^t).bit_count()
 if d>=3:continue
 k=3-d;isect=[i for i in a if i in b]
 if len(isect)<k:C.add(-x,-y);continue
 v=[]
 for i in isect:
  A0,B0=a[i],b[i];z=C.var()
  C.add(-A0,-B0,-z);C.add(A0,B0,-z);C.add(-A0,B0,z);C.add(A0,-B0,z);v.append(z)
 for sub in combinations(v,len(v)-k+1):C.add(-x,-y,*sub)
 paircnt+=1
base=f'/tmp/a373-unrestricted-{mode}-3'
C.dump(base+'.sign.cnf')
with open(base+'.slots','w') as f:json.dump(slots,f)
print('unrestricted sign geometry',len(slots),'slots',paircnt,'pair checks',C.n,'vars',len(C.C),'clauses',flush=True)
C.C=[[C.true]]
for ss in un:
 for x,y in zip(ss,ss[1:]):C.add(-y,x)
C.add(un[keys.index(anchor)][0])
C.exact_groups(un,99)
C.add(C.count([x for i,s in enumerate(keys) if s.bit_count()==3 for x in un[i]],14))
seen={}
for row,bound in zip(AA,BB):
 coeff=tuple(int(v) for v in row)
 if sum(coeff[i]*len(un[i]) for i in range(len(un)))<=bound:continue
 seen[coeff]=min(seen.get(coeff,int(bound)),int(bound))
for coeff,b in seen.items():
 xs=[x for i,v in enumerate(coeff) for x in un[i] for _ in range(v)]
 if b<0:C.add(-C.true);continue
 groups=[(v,un[i]) for i,v in enumerate(coeff) if v and un[i]]
 covered=[]
 def minimal(j,total,tup):
  if len(covered)>500:return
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
 if len(covered)<=500 and len(covered)<len(xs)*(min(b+1,len(xs)-b)+1)*2:
  for cl in covered:C.add(*cl)
 elif len(xs)-b<b+1:C.add(C.count([-x for x in xs],len(xs)-b))
 else:C.atmost(xs,b)
keyidx={s:i for i,s in enumerate(keys)}
for i in range(6):
 if i==2:continue
 p=[keyidx[s if ((s>>i)^(s>>(i+1)))&1==0 else s^(3<<i)] for s in keys]
 e=C.true
 for j,k in enumerate(p):
  for a,b in zip(un[j],un[k]):
   if a==b:continue
   C.add(-e,a,-b);z=C.var();C.add(-z,e);C.add(-z,-a,b);C.add(-z,a,-b);C.add(-e,-a,-b,z);C.add(-e,a,b,z);e=z
C.dump(base+'.master.cnf')
print('master',C.n,'vars',len(C.C),'clauses',len(seen),'group cuts',flush=True)
