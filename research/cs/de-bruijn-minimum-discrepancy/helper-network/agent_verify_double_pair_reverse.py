"""Independent actual successor replay of the two-pair sparse construction."""
from collections import Counter
from random import Random
from itertools import product
def F(w,k):return w[1:]+((w[0]+1)%k,)
def orbit(w,k):
 Q=[w];v=F(w,k)
 while v!=w:Q.append(v);v=F(v,k)
 return Q
def trans(w,q,k):return tuple((x+q)%k for x in w)
def shift(z,q):return tuple(z[(h-q)%len(z)]for h in range(len(z)))
def star(k,a,b):return tuple(1+int(h==a)-int(h==b)for h in range(k))
def safe(w,z,k):
 N=len(w);c=Counter(w);h=[c[i]+z[i]for i in range(k)]
 if min(z)<0 or sum(z)!=k or max(h)>N:return False
 return all(l<=sum(h[(i+j)%k]for j in range(l))<=N+l for l in range(2,k-1)for i in range(k))
def verify(k,T):
 a=k-5;A=a+2;C=a+3;D=a+4;d=a-1;N=len(T)+2;U=(1,)*k
 i=T.index(1);T1=T[:i]+(0,)+T[i+1:];j=T1.index(d);assert j<i;T2=T1[:j]+(a+1,)+T1[j+1:]
 Z={};P={}
 def add(w,z=None,full=True):
  Q=orbit(w,k)
  assert not full or len(Q)==k*N
  assert not set(Q)&set(P),('within construction collision',k,T,w)
  for s in Q:
   P[s]=F(s,k)
   if z is not None:Z[s]=z
  return Q
 def pair(x,y,Zx,Zy):
  X,Y=add(x),add(y)
  for i in range(k*N):
   q=((i-1)%(k*N))//N
   Z[X[i]]=shift(Zx,q);Z[Y[i]]=shift(Zy,q)
  for q in range(k):
   w,v=X[q*N],Y[q*N];assert w[1:]==v[1:];P[w],P[v]=P[v],P[w]
  return X,Y
 def swap(w,v):
  assert w!=v and w[1:]==v[1:]
  z=list(Z[w]);z[(w[0]+1)%k]+=1;z[(v[0]+1)%k]-=1
  assert tuple(z)==Z[v],('contact',k,T,w,v,Z[w],Z[v],z)
  P[w],P[v]=P[v],P[w]
 def f(w,n):
  for _ in range(n):w=F(w,k)
  return w
 X,Y=pair((a,0)+T,(A,0)+T,star(k,C,A),star(k,A,C))
 W=add((a+1,0)+T,U)
 for q in range(1 if k%2 else 2):swap(X[q*N],W[q*N])
 PX,PY=pair((D,)+T+(A,),(1,)+T+(A,),star(k,2,1),star(k,1,2))
 for q in range(1 if k%2 else 2):swap(PX[q*N],W[q*N+1])
 R=add((a+1,1)+T1,U)
 swap(PY[i+1],R[i+2])
 V=add((a+1,C)+T1,star(k,2,D),False)
 swap(R[1],f(V[0],1))
 H=add((a+1,C)+T2,star(k,2,1),False)
 swap(trans(f(V[0],j+2),4,k),trans(f(H[0],j+2),4,k))
 Q=add((A,C)+T2,U,False)
 swap(trans(H[0],4,k),trans(Q[0],4,k))
 assert set(P)==set(P.values())==set(Z)
 seen=set();s=X[0]
 while s not in seen:
  seen.add(s);v=P[s];z=Z[s]
  assert safe(s,z,k),(k,T,s,z)
  zz=list(z);zz[(s[0]+1)%k]+=1;zz[v[-1]]-=1
  assert s[1:]==v[:-1] and tuple(zz)==Z[v],(k,T,s,z,v,Z[v])
  s=v
 assert s==X[0]and seen==set(P)
 return len(P)
if __name__=='__main__':
 rng=Random(31)
 for k in(8,9,11,15):
  a=k-5;d=a-1;count=states=0
  T0=list(range(1,a+1))+[1,d]
  if d==1:T0=list(range(1,a+1))+[1,1]
  for r in range(30):
   T=T0+[rng.randrange(1,a+1)for _ in range(r%8)]
   rng.shuffle(T)
   # move all d copies before every 1, keep the remaining order randomized
   T=[x for x in T if x==d]+[x for x in T if x!=d]
   states+=verify(k,tuple(T));count+=1
  print(k,count,'tails',states,'states all successor/buffer/cycle checks PASS',flush=True)
