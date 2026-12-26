"""Test fixed orbit color laws for quaternary discrepancy construction.
A graph edge with difference e can be joined iff child depth=parent depth-e.
If all colored orbits plus four core cycles connect, any spanning-tree join works.
"""
from quaternary_template import calc
import itertools,random,time,sys,numpy as np
from collections import Counter
def data(n):
 m=4**(n-1);L=4*m;F=lambda s:s%m*4+(s//m+1)%4
 oid=[-1]*L;O=[];delta=[];forced=[]
 for s in range(L):
  if oid[s]>=0:continue
  q=[];v=s;A={0,1,2,3}
  while oid[v]<0:
   oid[v]=len(O);q.append(v)
   z=v;digits=set()
   for _ in range(n):digits.add(z%4);z//=4
   if len(digits)==1:A-=digits
   if digits<={0,1}:A-={0,1}
   if digits<={1,2}:A-={1,2}
   v=F(v)
  O.append(q);forced.append(len(A)==1)
  z=q[0];a=[0]*n
  for j in range(n-1,-1,-1):a[j]=z%4;z//=4
  D=[(a[-1]-a[0]-1)%4]+[(a[j-1]-a[j])%4 for j in range(1,n)]
  # histogram and adjacent statistics invariant under cyclic shifts
  h=[D.count(i)for i in range(4)]
  f=[h[1],h[2],h[3],sum(a!=b for a,b in zip(D,D[1:]+D[:1])),sum(a==b!=0 for a,b in zip(D,D[1:]+D[:1]))]
  f += [sum(a==i and b==j for a,b in zip(D,D[1:]+D[:1]))for i in range(1,4)for j in range(1,4)]
  delta.append(f)
 d0,p0,_=calc(n)
 for s in d0:
  if s not in p0:p0[s]=F(s)
 core=set(oid[s]for s in d0);comp={};R=set(d0)
 while R:
  s=min(R);i=len(O)+len(set(comp.values()));v=s
  while v in R:R.remove(v);comp[v]=i;v=p0[v]
 ed=set()
 for i,q in enumerate(O):
  if i in core:continue
  for s in q[:n]:
   a=s//m
   for e in (1,2,3):
    v=(a+e)%4*m+s%m;j=oid[v]
    if j!=i and j not in core:ed.add((i,j,e))
 rootedge=set()
 for u,du in d0.items():
  if p0[u]!=F(u):continue
  v=(du-1)%4*m+u%m;j=oid[v]
  if j in core:continue
  rootedge.add((comp[u],j,(u//m+1)%4))
 return O,core,np.array(delta,dtype=np.int64),np.array(forced),np.array(sorted(ed)),np.array(sorted(rootedge))
def score(D,c):
 O,core,feat,forced,ed,rootedge=D
 ids=np.arange(len(O)+4)
 def find(x):
  while ids[x]!=x:ids[x]=ids[ids[x]];x=ids[x]
  return x
 def join(a,b):
  a,b=find(a),find(b)
  if a!=b:ids[b]=a
 a,b,e=ed.T;ok=((c[a]-c[b])%4==e)
 for x,y in zip(a[ok],b[ok]):join(x,y)
 a,b,e=rootedge.T;ok=c[b]==e
 for x,y in zip(a[ok],b[ok]):join(x,y)
 r=find(len(O));return sum(find(i)==r for i in range(len(O)) if i not in core)+sum(find(i)==r for i in range(len(O),len(O)+4))
Ds=[data(n)for n in (4,5,6)]
total=sum(len(d[0])for d in Ds)
best=0;bestw=None;st=time.perf_counter()
def test(w,bias):
 global best,bestw
 s=0
 for D in Ds:
  O,core,feat,forced,ed,rootedge=D
  c=(feat@w+bias)%4;c[forced]=3
  s+=score(D,c)
 if s>best:
  best=s;bestw=(w.copy(),bias);print('best',s,'of',total,'w',w.tolist(),'bias',bias,'sec',round(time.perf_counter()-st,3),flush=True)
 return s
# start with simple digit count laws
F=len(Ds[0][2][0]);r=random.Random(31)
for ws in itertools.product(range(4),repeat=3):
 w=np.array(ws+(0,)*(F-3))
 for b in range(4):
  test(w,b)
for it in range(12000):
 if it%8==0 or bestw is None:w=np.array([r.randrange(4) for _ in range(F)]);b=r.randrange(4)
 else:
  w,b=bestw;w=w.copy()
  for _ in range(r.randint(1,3)):w[r.randrange(F)]=r.randrange(4)
 test(w,b)
 if best==total:break
 if time.perf_counter()-st>95:break
print('done',best,total,flush=True)
if bestw:
 w,b=bestw
 for n in range(7,10):
  D=data(n);O,core,feat,forced,_,_=D;c=(feat@w+b)%4;c[forced]=3
  print('higher',n,score(D,c),len(O),flush=True)
