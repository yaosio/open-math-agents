"""Independent actual successor replay of explicit short y/w local triples."""
from math import gcd
from itertools import product
from collections import Counter
def F(w,k):return w[1:]+((w[0]+1)%k,)
def orbit(w,k):
 O=[w];v=F(w,k)
 while v!=w:O.append(v);v=F(v,k)
 return O
def shift(z,q):return tuple(z[(i-q)%len(z)]for i in range(len(z)))
def star(k,a,b):
 z=[1]*k;z[a]+=1;z[b]-=1;return tuple(z)
def safe(w,z,k):
 N=len(w);c=Counter(w);h=[c[i]+z[i]for i in range(k)]
 if min(z)<0 or sum(z)!=k or max(h)>N:return False
 return all(l<=sum(h[(i+j)%k]for j in range(l))<=N+l for l in range(2,k-1)for i in range(k))
def key(w,k):
 d=((w[-1]-w[0]-1)%k,)+tuple((x-y)%k for x,y in zip(w,w[1:]))
 return min(d[j:]+d[:j]for j in range(len(d)))
def run(k,n):
 a=k-5;allstates=set();sources=set();sizes=[]
 for d in (4,5):
  if (k-1)%d:continue
  r=(k-1)//d
  if r<2 or n%r:continue
  p=n//r;c=k-d;b=(a-c-1)%k;cnt=0
  for tail in product(range(a-(d-4),a+1),repeat=p-1):
   B=(a,)+tail;x=tuple((x+j*c)%k for j in range(r)for x in B)
   if key(x,k) in sources:continue
   xo=orbit(x,k)
   if len(xo)!=k*p:continue
   sources.add(key(x,k))
   y=(b,)+x[1:];w=(a-1,)+x[1:];yo=orbit(y,k);wo=orbit(w,k)
   assert len(yo)==len(wo)==k*n
   assert not(set(xo)&set(yo)or set(xo)&set(wo)or set(yo)&set(wo))
   assert not allstates.intersection(xo+yo+wo),('cross triple',k,n,r,x)
   allstates.update(xo+yo+wo)
   ZX=star(k,a,a+1);ZY=star(k,a+1,(a+1-c)%k);Z={};P={}
   for i,v in enumerate(xo):
    q=(((i-1)%(k*p))//p)*c%k
    Z[v]=shift(ZX,q);P[v]=F(v,k)
   for i,v in enumerate(yo):
    q=((i-1)%(k*n))//n
    Z[v]=shift(ZY,q);P[v]=F(v,k)
   for v in wo:Z[v]=(1,)*k;P[v]=F(v,k)
   for q in range(k):
    X=xo[q*n%(k*p)];Y=yo[q*n];P[X],P[Y]=P[Y],P[X]
   g=gcd(k,c+1)
   for q in range(g):
    Y=yo[q*n];W=wo[q*n];P[Y],P[W]=P[W],P[Y]
   for v,z in Z.items():
    u=P[v];assert safe(v,z,k),(k,n,v,z)
    zz=list(z);zz[(v[0]+1)%k]+=1;zz[u[-1]]-=1
    assert u[:-1]==v[1:] and tuple(zz)==Z[u],(k,n,v,z,u,Z[u])
   v=x;seen=set()
   while v not in seen:seen.add(v);v=P[v]
   assert v==x and seen==set(Z)
   cnt+=1
  sizes.append((d,cnt))
 print(k,n,'local pairs by d',sizes,'all states',len(allstates),flush=True)
for k,n in ((9,6),(11,6),(13,6),(16,6),(21,20)):run(k,n)
