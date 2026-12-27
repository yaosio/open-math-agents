from math import comb
from itertools import product
import time
N=49;E=153; W=[1,-7,9,-3,5,-11]; F=[(w*w-47)//2 for w in W]
QWEIGHTS={0,256,384,448,480,496,512,528,544,576,640,768}
def K(n,k,w):return sum((-1)**j*comb(w,j)*comb(n-w,k-j) for j in range(max(0,k-(n-w)),min(k,w)+1))
def solve3(u,v,z):
 a,b,c=W[:3];out=[]
 for t,s,r in ((a,b,c),(b,a,c),(c,a,b)):
  num=z-(s+r)*v+s*r*u;den=(t-s)*(t-r)
  if num%den:return None
  out.append(num//den)
 return out
rows=[]
for i,j in sorted(product(range(N+1),range(E+1)),key=lambda p:sum(p)):
 if i+j>4:break
 rows.append((i,j,comb(N,i)*comb(E,j),[K(N,i,(N-w)//2)*K(E,j,(E-e)//2) for w,e in zip(W,F)]))
t=time.time()
for zero in [0,1]:
 survivors={};stat=[0,0,0]
 S=1024*zero-N;Q=1024*N-N*N
 for q in sorted(QWEIGHTS):
  for a in range(q+1):
   for b in range(q+1-a):
    c=q-a-b
    z=solve3(1023-q,S-a*W[3]-b*W[4]-c*W[5],Q-a*W[3]**2-b*W[4]**2-c*W[5]**2)
    if z is None or min(z)<0:continue
    stat[0]+=1
    n=z+[a,b,c]
    e2=E*E+sum(c*w*w for c,w in zip(n,F))
    if e2%1024 or not E<=e2//1024<=4*E:continue
    stat[1]+=1
    ok=True
    for i,j,v,C in rows:
     val=v+sum(c*x for c,x in zip(n,C))
     if val<0 or val%1024:ok=False;break
    if ok:survivors.setdefault(q,[]).append(n)
 print('zero',zero,'counts',stat,'qcounts',[(q,len(v)) for q,v in survivors.items()],'seconds',time.time()-t,flush=True)
 for q,v in survivors.items():print(q,'n11 range',min(x[-1] for x in v),max(x[-1] for x in v),'e2 range',min((E*E+sum(c*w*w for c,w in zip(n,F)))//1024 for n in v),max((E*E+sum(c*w*w for c,w in zip(n,F)))//1024 for n in v),'samples',v[:1],flush=True)
