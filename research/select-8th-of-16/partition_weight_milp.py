"""Exploratory exact feature counts for a rank-partition weight.
A proved condition W(child0)+W(child1)>=W(parent) with terminal weight1
would imply a valid lower bound. Sampled LP is NOT a proof."""
import itertools,random,collections,time,json,gzip,numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
from functools import lru_cache
from projection_bound import below,bits,add,solved
s=open('verify_grouped_graph.py').read();exec(s[s.index('def stream_items('):s.index('t=time.monotonic();prior=')])
@lru_cache(maxsize=100000)
def hist(P,k):
 n=len(P);B=below(P);full=(1<<n)-1;v=[0]*16
 for L0 in itertools.combinations(range(n),k-1):
  L=sum(1<<x for x in L0)
  if any(B[x]&~L for x in L0):continue
  U=full^L;mins=[x for x in bits(U) if not B[x]&U];maxL=sum(1<<x for x in bits(L) if not P[x]&L)
  b=len(mins)-1
  for e in mins:
   h=b+(maxL&~B[e]).bit_count()
   v[h]+=1
 return np.array(v,dtype=np.int64)
def pairs(P):
 B=below(P);C=[(P[i],B[i])for i in range(len(P))];seen=set()
 for i in range(len(P)):
  for j in range(i+1,len(P)):
   if (P[i]|B[i])>>j&1:continue
   z=tuple(sorted((C[i],C[j])))
   if z in seen:continue
   seen.add(z);yield i,j
r=random.Random(20261224);sample=[];root=[]
for n in range(3,11):
 for k in range(1,n//2+1):
  sample.append(((0,)*n,k));root.append(((0,)*n,k))
  for _ in range(12):
   P=(0,)*n
   for z in range(r.randint(1,n*n//3)):
    ps=list(pairs(P))
    if not ps:break
    a,b=r.choice(ps)
    if r.randrange(2):a,b=b,a
    P=add(P,a,b)
   sample.append((P,k))
for n in (11,12,13,14,15,16):
 k=(n+1)//2;sample.append(((0,)*n,k));root.append(((0,)*n,k))
 for _ in range(8):
  P=(0,)*n
  for z in range(r.randint(n,n*n//4)):
   ps=list(pairs(P))
   if not ps:break
   a,b=r.choice(ps)
   if r.randrange(2):a,b=b,a
   P=add(P,a,b)
  sample.append((P,k))
C=set();disj=set();t=time.monotonic();violations=collections.Counter();worst={};examples={}
for q,(P,k) in enumerate(sample):
 H=hist(P,k)
 if solved(P,k):continue
 for i,j in pairs(P):
  A=hist(add(P,i,j),k);B=hist(add(P,j,i),k)
  C.add(tuple((H-A-B).tolist()))
  disj.add(tuple(sorted((tuple((H-2*A).tolist()),tuple((H-2*B).tolist())))))
  for threshold in (2,3,4,5,6,7):
   w=np.array([2**max(0,h-threshold)for h in range(16)],dtype=np.int64)
   x=int(H@w);y=max(int(A@w),int(B@w))
   if x>2*y:
    violations[threshold]+=1
    if x/(2*y)>worst.get(threshold,0):
     worst[threshold]=x/(2*y);examples[threshold]=(P,k,i,j,x,y)
 if q%100==0:print('sample',q,'constraints',len(C),'time',time.monotonic()-t,flush=True)
print('threshold violations',violations,'worst',worst,'examples',examples,flush=True)
sc=np.array([2**i for i in range(16)],dtype=float)
rows=[];cols=[];vals=[];rhs=[];bs=0
for a,b in sorted(disj):
 for v in (a,b)if a!=b else (a,):
  arr=np.array(v,dtype=float)*sc
  norm=max(np.max(np.abs(arr)),1)
  arr/=norm;big=float(np.maximum(arr,0).sum())+1
  row=len(rhs)
  for j,x in enumerate(arr):
   if x:rows.append(row);cols.append(j);vals.append(float(x))
  if a!=b:
   rows.append(row);cols.append(16+bs);vals.append(-big if v==a else big)
  rhs.append(big if a!=b and v==b else 0)
 if a!=b:bs+=1
for i in range(15):
 row=len(rhs);rows.extend((row,row));cols.extend((i,i+1));vals.extend((1.,-2.));rhs.append(0.)
matrix=coo_matrix((vals,(rows,cols)),shape=(len(rhs),16+bs)).tocsc()
obj=np.zeros(16+bs);obj[15]=-1
integ=np.zeros(16+bs);integ[16:]=1
lb=np.r_[1/sc,np.zeros(bs)];ub=np.ones(16+bs);lb[0]=1
t=time.monotonic()
res=milp(obj,integrality=integ,bounds=Bounds(lb,ub),constraints=LinearConstraint(matrix,np.full(len(rhs),-np.inf),rhs),options={'time_limit':45,'mip_rel_gap':.01})
print('MILP disjunctive constraints',len(disj),'status',res.message,'seconds',time.monotonic()-t,flush=True)
if res.x is not None:
 w=res.x[:16]*sc; W=hist((0,)*16,8)@w
 print('weights',w,'root weight',W,'log2',np.log2(W),flush=True)
