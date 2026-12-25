"""Exact multi-event affine moment lower bound for pair/triple corridors
and universal triples rescued by an outside variable."""
from fractions import Fraction
from pathlib import Path
from itertools import combinations
from functools import lru_cache
from math import comb
import numpy as np,re,time
F=730;N=F**14
# typ0=pair corridor; typ1=triple corridor; typ2=universal triple one outsider.
M2=np.fromfile('controlled-corridor-pair-moments.bin',dtype=np.uint64).reshape(-1,3).astype(np.int64)
M3=np.fromfile('controlled-corridor-moments.bin',dtype=np.uint64).reshape(-1,3).astype(np.int64)
MU=np.fromfile('strong-four-moments.bin',dtype=np.uint64).reshape(-1,3).astype(np.int64)
T={(0,1):M2[:64].reshape(4,16,3),(0,2):M2[64:].reshape(4,256,3),(1,1):M3[:800].reshape(8,100,3),(1,2):M3[800:].reshape(8,10000,3),(2,1):MU[:784].reshape(1,784,3),(2,2):MU[784:].reshape(1,-1,3)}
log=Path('strong-four-corridor-moments.log').read_text()
single=tuple(map(int,re.search(r'single moments (\d+) (\d+) (\d+)',log).groups()))
same=tuple(map(int,re.search(r'different outsider moments (\d+) (\d+) (\d+)',log).groups()))
cross3={int(g):tuple(map(int,(a,b,c)))for g,a,b,c in re.findall(r'cross corridor (\d+) (\d+) (\d+) (\d+)',log)}
def mult(a,b):
 x,y,z=a;v,w,q=b
 return x*v,y*v+x*w,z*v+2*y*w+x*q
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,k):return tuple(x*k for x in a)
def free(f,r):
 a=3**f;b=2*f*3**(f-1)if f else 0;c=b+4*f*(f-1)*3**(f-2)if f>=2 else b
 return a,b+r*a,c+2*r*b+r*r*a
H=(730,sum(comb(6,i)*2**i*i for i in range(7))+7,sum(comb(6,i)*2**i*i*i for i in range(7))+49)
@lru_cache(None)
def whole(k):return (1,0,0)if not k else mult(H,whole(k-1))
P={(2,0):single}
for typ,k in [(0,2),(1,3)]:
 d=typ+1;rad=3**d+1;w=[free(6-d,sum(z//3**i%3!=0 for i in range(d)))if z!=rad-1 else (1,7,49)for z in range(rad)]
 for g in range(1<<k):
  v=(0,0,0)
  for i,t in enumerate(T[typ,1][g]):v=plus(v,mult(tuple(map(int,t)),mult(w[i%rad],w[i//rad])))
  P[typ,g]=v
@lru_cache(None)
def grouped(typ,g,maps):
 d=typ+1;rad=3**d+1;h=len(maps);table=T[typ,h][g];idx=np.arange(len(table),dtype=np.int64);key=np.zeros(len(table),dtype=np.int64);delta=np.zeros(len(table),dtype=np.int64);mul=1
 for mp in maps:
  b=3**len(mp)+1
  lut=np.array([sum((z//3**x%3)*3**i for i,x in enumerate(mp))if z!=rad-1 else b-1 for z in range(rad)],dtype=np.int64)
  shift=np.array([sum(z//3**x%3!=0 for x in range(d)if x not in mp)if z!=rad-1 else 0 for z in range(rad)],dtype=np.int64)
  for _ in range(2):key+=mul*lut[idx%rad];delta+=shift[idx%rad];idx//=rad;mul*=b
 v=np.zeros((mul,3),dtype=np.int64);np.add.at(v[:,0],key,table[:,0]);np.add.at(v[:,1],key,table[:,1]+delta*table[:,0]);np.add.at(v[:,2],key,table[:,2]+2*delta*table[:,1]+delta*delta*table[:,0]);return v
@lru_cache(None)
def mixed(t1,t2,g1,g2,m1,m2,unions):
 A=grouped(t1,g1,m1);B=grouped(t2,g2,m2);h=len(m1);acc=(0,0,0);sizes=[3**len(m)+1 for m in m1]
 for i,(a,b)in enumerate(zip(A,B)):
  if not a[0]or not b[0]:continue
  f=r=0;q=i
  for size,u in zip(sizes,unions):
   for _ in range(2):
    d=q%size;q//=size
    if d==size-1:r+=7
    else:
     f+=6-u
     while d:r+=d%3!=0;d//=3
  acc=plus(acc,mult(mult(tuple(map(int,a)),tuple(map(int,b))),free(f,r)))
 k=2 if t1==0 else 3;l=2 if t2==0 else 3
 return mult(acc,whole(2*(7-k-l+h)))
def solve(A,b):
 z=[list(map(Fraction,a))+[Fraction(v)]for a,v in zip(A,b)];m=len(b)
 for i in range(m):
  j=next(j for j in range(i,m)if z[j][i]);z[i],z[j]=z[j],z[i];q=z[i][i];z[i]=[x/q for x in z[i]]
  for j in range(m):
   if j!=i:
    q=z[j][i];z[j]=[x-q*y for x,y in zip(z[j],z[i])]
 return [a[-1]for a in z]
pairs=list(combinations(range(7),2));triples=list(combinations(range(7),3))
events=[[(0,x,None)for x in pairs],[(1,x,None)for x in triples],[(2,x,y)for x in triples for y in range(7)if y not in x]]
def loc(E,C,v):
 typ,S,p=E;order=C+[u for u in S if u not in C];return [u for u in order if u!=v]+([] if typ!=2 else [p])
for goal in (1,7,31,127):
 gl=lambda s:sum((goal>>v&1)<<i for i,v in enumerate(s))
 def joint(A,B):
  ta,a,pa=A;tb,b,pb=B;C=sorted(set(a)&set(b));h=len(C);ka=len(a);kb=len(b)
  aa=C+[v for v in a if v not in C];bb=C+[v for v in b if v not in C]
  ga=0 if ta==2 else gl(aa);gb=0 if tb==2 else gl(bb)
  if h==0:return mult(mult(P[ta,ga],P[tb,gb]),whole(2*(7-ka-kb)))
  if h==3:
   if ta==tb==2:return mult(same,whole(8))
   return mult(cross3[ga if ta==1 else gb],whole(8))
  m1=[];m2=[];unions=[]
  for v in C:
   x=loc(A,C,v);y=loc(B,C,v);c=sorted(set(x)&set(y));m1.append(tuple(x.index(q)for q in c));m2.append(tuple(y.index(q)for q in c));unions.append(len(set(x)|set(y)))
  return mixed(ta,tb,ga,gb,tuple(m1),tuple(m2),tuple(unions))
 E=[];M=[]
 for typ,ev in enumerate(events):
  t=(0,0,0)
  for _,s,p in ev:t=plus(t,mult(P[typ,0 if typ==2 else gl(s)],whole(2*(7-len(s)))))
  E.append(t)
 for i in range(3):
  row=[]
  for j in range(3):
   if j<i:row.append(M[j][i]);continue
   if j==i:
    t=E[i]
    for a,b in combinations(events[i],2):t=plus(t,scale(joint(a,b),2))
   else:
    t=(0,0,0)
    for a in events[i]:
     for b in events[j]:t=plus(t,joint(a,b))
   row.append(t)
  M.append(row)
 v=[E[i%3][i//3]for i in range(6)]
 mat=[[M[i%3][j%3][i//3+j//3]for j in range(6)]for i in range(6)]
 x=solve(mat,v);bound=sum(a*b for a,b in zip(v,x))/N
 print('goal',goal,'combined 3 event groups affine lower',float(bound),bound,flush=True)
