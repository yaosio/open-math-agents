"""Exact CNF for double-cycle invariant 100-codes containing a normalized 7-word M-fiber.
CNF alone is equivalent to restricted target; optional redundant structural cuts proved in notes.
"""
import numpy as np,itertools as it,sys,pathlib
W=np.array(list(it.product(range(3),repeat=7)),dtype=np.int8);N=len(W);P=np.array([3**i for i in reversed(range(7))]);g=W[:,[1,2,0,4,5,3,6]]@P;D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2)
O=[tuple(sorted({i,g[i],g[g[i]]})) for i in range(N) if i==min(i,g[i],g[g[i]]) and (i==g[i] or D[i,g[i]]>=3)]
class CNF:
 def __init__(self,n):self.n=n;self.C=[];self.Y={};self.true=self.var();self.add(self.true)
 def var(self):self.n+=1;return self.n
 def add(self,*c):self.C.append(c)
 def count(self,xs,j):
  # recurrence y(i,j) iff >=j successes among first i variables; repeated literals permitted
  xs=tuple(xs);key=(xs,j)
  if j<=0:return self.true
  if j>len(xs):return -self.true
  if key in self.Y:return self.Y[key]
  a=self.count(xs[:-1],j);b=self.count(xs[:-1],j-1);x=xs[-1];y=self.var();self.Y[key]=y
  self.add(-a,y);self.add(-b,-x,y);self.add(-y,a,b);self.add(-y,a,x);return y
 def exact(self,xs,k):self.add(self.count(xs,k));self.add(-self.count(xs,k+1))
 def atmost(self,xs,k):self.add(-self.count(xs,k+1))
 def dump(self,p):
  with open(p,'w') as f:f.write(f'p cnf {self.n} {len(self.C)}\n');f.writelines(' '.join(map(str,c))+' 0\n' for c in self.C)
case=int(sys.argv[1]);f=int(sys.argv[2]);line=open('/tmp/a373-largeM.txt').read().splitlines()[case-1];forced=sorted({x for t in [81+int(x) for x in line.split()] for x in (t,g[t],g[g[t]])});S=[o for o in O if min(D[o[0],forced])>=3];C=CNF(len(S));
for i,o in enumerate(S,1):
 for j,b in enumerate(S[:i-1],1):
  if min(D[o[0],list(b)])<3:C.add(-i,-j)
C.exact([i for i,o in enumerate(S,1) if len(o)==1],f); C.exact([i for i,o in enumerate(S,1) if len(o)==3],(79-f)//3)
for axis in (0,3):
 ps=list(it.product(range(3),repeat=3));rot=lambda a:a[1:]+a[:1];reps=sorted({min(p,rot(p),rot(rot(p))) for p in ps});
 counts={};offs={}
 for p in reps:
  counts[p]=[i for i,o in enumerate(S,1) for x in o if tuple(W[x,axis:axis+3])==p];offs[p]=sum(tuple(W[x,axis:axis+3])==p for x in forced)
  if len(set(p))==3:C.atmost(counts[p],6-offs[p])
 for p,q in it.combinations(reps,2):
  if min(sum(a!=b for a,b in zip(p,r)) for r in (q,rot(q),rot(rot(q))))!=1:continue
  for a in range(7,10):
   C.add(-C.count(counts[p],a-offs[p]),-C.count(counts[q],10-a-offs[q])); C.add(-C.count(counts[q],a-offs[q]),-C.count(counts[p],10-a-offs[p]))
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
 m=sum(D[y,x]<=2 for x in forced);assert m%3==0;C.atmost(v,2-m//3)
p=f'/tmp/a373-largeM-{case}-{f}'+('-balanced' if len(sys.argv)>3 else '')+'.cnf';C.dump(p);print(case,f,'vars',C.n,'clauses',len(C.C),'vertices',len(S),flush=True)
