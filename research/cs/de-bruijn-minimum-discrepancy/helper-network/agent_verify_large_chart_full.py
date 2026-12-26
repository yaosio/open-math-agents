"""Exact word-level replay for the Section 7 chart construction (small finite control).
All 2^5 minimal-size K=6 gadget seeds simultaneously, not just chart keys.
"""
from itertools import product
from collections import Counter
from time import monotonic
def F(w,k):return w[1:]+((w[0]+1)%k,)
def orbit(w,k):
 W=[w];v=F(w,k)
 while v!=w:W.append(v);v=F(v,k)
 return W
def shift(z,q):return tuple(z[(i-q)%len(z)]for i in range(len(z)))
def star(k,a,g):
 z=[1]*k;z[a]+=1;z[(a+g)%k]-=1;return tuple(z)
def safe(w,z,k):
 N=len(w);cnt=Counter(w);h=[cnt[i]+z[i]for i in range(k)]
 if min(z)<0 or sum(z)!=k or max(h)>N:return False
 for l in range(2,k-1):
  for i in range(k):
   s=sum(h[(i+j)%k]for j in range(l))
   if not l<=s<=N+l:return False
 return True
def run(k):
 n=4*k+1;L=k-4;a=L-1;B1=set(range(1,L+1));A=0;U=(1,)*k
 pre=(a,a,a-1,1)+tuple(range(L));suf=tuple(reversed(range(L)))
 chartP=(a+3,)+tuple(reversed(range(a)))+(a+2,a+1,a,a+4)
 assert len(chartP)==k and len(set(chartP))==k
 Z={};P={};contacts=[];allseeds=[]
 def add(w,z):
  for v in orbit(w,k):
   if v in Z:assert Z[v]==z,('palette conflict',k,w,v,z,Z[v])
   else:Z[v]=z;P[v]=F(v,k)
 def cjoin(x,y):
  assert x[1:]==y[1:] and x!=y
  g=list(Z[x]);g[(x[0]+1)%k]+=1;g[(y[0]+1)%k]-=1
  assert tuple(g)==Z[y],('contact',x,y,Z[x],Z[y],g)
  contacts.append((x,y))
 def edge(w,v,z,z1):
  D=[i for i,(b,c)in enumerate(zip(w,v))if b!=c]
  assert len(w)==len(v)==n and len(D)==1,D
  i=D[0];add(w,z);add(v,z1)
  for _ in range(i):w=F(w,k);v=F(v,k)
  for q in range(k):
   x=tuple((b+q)%k for b in w);y=tuple((b+q)%k for b in v)
   g=list(z);g[(x[0]+1)%k]+=1;g[(y[0]+1)%k]-=1
   if tuple(g)==z1:cjoin(x,y);return
  raise AssertionError('no compatible phase')
 def chart_field(w):return w[2*k:4*k]
 def pair(w,i,b,c):
  x=2*k+2*i;return w[:x]+(b,c)+w[x+2:]
 def replace(w,i,b):
  return w[:i]+(b,)+w[i+1:]
 # Full backbone with per-state palette and actual contacts.
 w=chartP+(1,)*k+(2,)*(n-2*k);add(w,U);W={sum(w)%k:w}
 for s in range(k-1):
  for j in range(s+k-1,s-1,-1):
   d=w[j]
   if d==1:continue
   assert w[j+1]==1
   h=replace(w,j+1,d);v=replace(h,j,1);z=star(k,A,d-1)
   edge(w,h,U,z);edge(h,v,z,U);w=v
  c=w
  for _ in range(s+1):c=F(c,k)
  assert c[:k]==chartP and chart_field(c)==(2,)*(2*k)
  W[sum(c)%k]=c
 assert len(W)==k
 # One tag-backbone path per class.
 V={}
 for r,w in W.items():
  v=w[:2*k]+(1,2)*k+w[4*k:];v=pair(v,r,2,1);V[r]=v
  assert sum(v)%k==r;add(v,U)
  d=0
  for i in range(k):
   if i==r:continue
   h=pair(v,i,2,2);edge(v,h,star(k,A,d),star(k,A,d+1));v=h;d+=1
  edge(v,w,star(k,A,d),U)
 # Restrict 2K exact positions of T: U begins with shifted complete B block L,
 # tag field starts at U index K; in T indices K-L=4 through 4+2K-1.
 m=n-len(pre)-len(suf);field0=k-L;fields=range(field0,field0+2*k)
 coords=[j for j in range(m)if j not in fields];assert len(coords)==n-4*k+4
 for vals in product(range(L),repeat=len(coords)):
  T=[-1]*m
  for i,j in enumerate(fields):T[j]=i%2
  for i,j in enumerate(coords):T[j]=vals[i]
  x=pre+tuple(T)+suf;y=(a+2,)+x[1:];w=(a+1,)+x[1:]
  xo,yo,wo=[orbit(i,k)for i in (x,y,w)]
  assert all(len(o)==k*n for o in (xo,yo,wo)) and not (set(xo)&set(yo) or set(xo)&set(wo) or set(yo)&set(wo))
  assert not (set(xo+yo+wo)&Z.keys()),('gadget overlap',x)
  ZX=star(k,a+3,-1);ZY=star(k,a+2,1)
  for i in range(k*n):
   q,j=divmod((i-1)%(k*n),n)
   for o,z in ((xo,ZX),(yo,ZY)):Z[o[i]]=shift(z,q);P[o[i]]=F(o[i],k)
  for q in range(k):
   p,qv=xo[q*n],yo[q*n];P[p],P[qv]=P[qv],P[p]
  add(w,U)
  for q in range(1 if k%2 else 2):cjoin(xo[q*n],wo[q*n])
  ww=wo[n-L];v=(a+3,)+ww[1:];u=replace(v,k-1,a+4);allseeds.append(u)
  assert u[:k]==chartP and set(u[k:])<=B1 and chart_field(u)==(1,2)*k,(x,u)
  z=star(k,a+1,3);add(v,z);add(u,U);cjoin(ww,v);edge(v,u,z,U)
  r=sum(u)%k;h=pair(u,r,2,2);b=pair(h,r,2,1)
  edge(u,h,U,star(k,A,1));edge(h,b,star(k,A,1),U)
  v=b
  for j,c in enumerate(V[r]):
   if v[j]==c:continue
   h=replace(v,j,c);edge(v,h,star(k,A,sum(v)-r),star(k,A,sum(h)-r));v=h
  assert v==V[r]
 # Independent exact connected component IDs before actual swaps.
 ids={};parents=[]
 for w in P:
  if w in ids:continue
  i=len(parents);parents.append(i);v=w
  while v not in ids:ids[v]=i;v=P[v]
  assert v==w,('not permutation',w,v)
 def root(i):
  while parents[i]!=i:parents[i]=parents[parents[i]];i=parents[i]
  return i
 merged=0
 for w,v in contacts:
  i,j=root(ids[w]),root(ids[v])
  if i==j:continue
  P[w],P[v]=P[v],P[w];parents[i]=j;merged+=1
 assert len({root(i)for i in range(len(parents))})==1
 assert set(P)==set(P.values())==set(Z)
 for w,z in Z.items():
  y=P[w];assert safe(w,z,k),(w,z)
  g=list(z);g[(w[0]+1)%k]+=1;g[y[-1]]-=1
  assert y[:-1]==w[1:] and tuple(g)==Z[y],('recurrence',w,y,z,Z[y])
 # Replay actual final permutation without trusting DSU.
 w=next(iter(P));v=P[w];count=1
 while v!=w:
  count+=1;assert count<=len(P);v=P[v]
 assert count==len(P)
 print(k,n,'gadget seeds',len(allseeds),'states',len(Z),'contacts',len(contacts),'actual merges',merged,'one safe cycle',flush=True)
run(6)
