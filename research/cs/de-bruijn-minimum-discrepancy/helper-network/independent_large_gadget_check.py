"""Independent finite controls of the parametric gadget (not universal proof)."""
import itertools,random
R=random.Random(19)
def F(x,k):return x[1:]+((x[0]+1)%k,)
def orbit(w,k):
 out=[w];x=F(w,k)
 while x!=w:out.append(x);x=F(x,k)
 return out
def shift(z,q):return tuple(z[(i-q)%len(z)]for i in range(len(z)))
def star(k,a,b):
 z=[1]*k;z[a]+=1;z[b]-=1;return tuple(z)
def safe(w,z,k):
 N=len(w);h=[w.count(i)+z[i]for i in range(k)]
 if min(z)<0 or sum(z)!=k or max(h)>N:return False
 for l in range(2,k-1):
  for i in range(k):
   s=sum(h[(i+j)%k]for j in range(l))
   if not l<=s<=N+l:return False
 return True
def verify(k,n,Ts):
 L=k-4;a=L-1;pre=(a,a)+tuple(range(L))+(1,);suf=tuple(reversed(range(L)))
 Z={};P={};merges=[];nonfree=set();free_seeds=set()
 def add(w,z):
  for v in orbit(w,k):
   if v in Z:assert Z[v]==z
   else:Z[v]=z;P[v]=F(v,k)
 for T in Ts:
  x=pre+T+suf;y=(a+2,)+x[1:];w=(a+1,)+x[1:]
  assert len(x)==n
  xo,yo,wo=[orbit(i,k)for i in (x,y,w)]
  assert all(len(o)==k*n for o in (xo,yo,wo))
  assert not(set(xo)&set(yo)or set(xo)&set(wo)or set(yo)&set(wo))
  assert not nonfree.intersection(xo+yo+wo)
  nonfree.update(xo+yo+wo)
  ZX=star(k,a+3,a+2);ZY=star(k,a+2,a+3)
  for i in range(k*n):
   q,j=divmod((i-1)%(k*n),n)
   for o,z in ((xo,ZX),(yo,ZY)):
    Z[o[i]]=shift(z,q);P[o[i]]=F(o[i],k)
  for q in range(k):
   p,qv=xo[q*n],yo[q*n];P[p],P[qv]=P[qv],P[p]
  add(w,(1,)*k)
  for q in range(1 if k%2 else 2):
   xq,wq=xo[q*n],wo[q*n];P[xq],P[wq]=P[wq],P[xq]
  ww=wo[n-L];v=(a+3,)+ww[1:]
  index=v.index(2);assert v.count(2)>=2
  u=v[:index]+(a+4,)+v[index+1:]
  assert len(set(u))==k and all(len(set(t))<k for t in orbit(v,k))
  assert not set(orbit(v,k)).intersection(nonfree)
  assert not set(orbit(u,k)).intersection(nonfree)
  add(v,star(k,a+1,a+4));add(u,(1,)*k)
  merges.append((ww,v))
  # rotate same cut where changed letter becomes first, preserving constant reservoir
  vv=v;uu=u
  for _ in range(index+(a+1)*n):vv=F(vv,k);uu=F(uu,k)
  merges.append((vv,uu));free_seeds.add(u)
 # If duplicate contacts share phase exact transpositions can still be chosen
 # whenever distinct components are joined. Recompute component membership.
 def cycles():
  ids={}
  for w in P:
   if w in ids:continue
   x=w
   while x not in ids:ids[x]=w;x=P[x]
   assert x==w
  return ids
 for s,t in merges:
  ids=cycles()
  if ids[s]!=ids[t]:P[s],P[t]=P[t],P[s]
 assert set(P)==set(P.values())==set(Z)
 for w,z in Z.items():
  assert safe(w,z,k),(k,n,w,z)
  y=P[w];assert y[:-1]==w[1:]
  upd=list(z);upd[(w[0]+1)%k]+=1;upd[y[-1]]-=1
  assert tuple(upd)==Z[y],(k,n,w,y,z,Z[y],upd)
 ids=cycles();assert set(ids.values())<=set(ids[w]for w in free_seeds)
 print(k,n,len(Ts),'states',len(Z),'components',len(set(ids.values())))
for k in range(6,11):
 L=k-4;n=2*L+5
 Ts=list(itertools.product(range(L),repeat=2))
 verify(k,n,Ts)
