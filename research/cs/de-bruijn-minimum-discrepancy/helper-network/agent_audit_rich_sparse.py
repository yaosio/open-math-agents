"""Tiny adversarial controls for maximal-head charts and sparse local gadgets."""
from itertools import product
from collections import Counter,defaultdict
from random import Random
def F(w,k):return w[1:]+((w[0]+1)%k,)
def phases(w,k):
 v=w
 for j in range(len(w)):
  yield j,v
  v=F(v,k)
def key(w,k):
 d=((w[-1]-w[0]-1)%k,)+tuple((x-y)%k for x,y in zip(w,w[1:]))
 return min(d[j:]+d[:j]for j in range(len(d)))
def free(w,k):
 S=set(w);first={};last={}
 for i,a in enumerate(w):first.setdefault(a,i);last[a]=i
 return all(a in S or ((a-1)%k in S and (a+1)%k in S and first[(a-1)%k]<last[(a+1)%k])for a in range(k))
def chart(w,k):
 a=k-5;B=range(a+1);H=4*k
 C=Counter(w)
 return (w[0]==a+1 and C[a+1]==1 and all(C[b]>=H for b in B) and C[a+2]<=3*k and C[a+3]<=3 and C[a+4]<=2
 and all(sum(x==0 for x in w[:j])>=4 for j,b in enumerate(w) if b in (a+3,a+4)))
R=Random(52)
for k in range(6,11):
 a=k-5;B=tuple(range(a+1));H=4*k
 for _ in range(12):
  tail=[b for b in B for _ in range(H)] + [a+2]*R.randrange(3*k+1)+[a+3]*R.randrange(4)+[a+4]*R.randrange(3)
  # retain four zeros then shuffle rest
  for i in range(4):tail.remove(0)
  R.shuffle(tail);w=(a+1,)+(0,)*4+tuple(tail);assert chart(w,k)
  for j,v in phases(w,k):
   q=(a+1-v[0])%k;h=tuple((x+q)%k for x in v)
   if chart(h,k):assert j==0 and h==w,(k,j,w,h)
 print('chart random extremal count controls',k,12,flush=True)
for k,n in [(6,10),(7,7),(8,6)]:
 a=k-5;B=range(a+1);D=defaultdict(list);C=Counter();F0=[]
 for T in product(B,repeat=n-1):
  x=(a,)+T
  # support full B, duplicated a sufficient for maximal-head charts
  if set(x)!=set(B) or x.count(a)<2:continue
  for h,typ in [(a,'x'),(a+1,'w'),(a+2,'y')]:D[key((h,)+T,k)].append((typ,x))
  w=(a+1,)+T;C['source']+=1
  # Determine whether w has a free orbit neighbor anywhere, irrespective of marker-specific edit.
  if any(free(w[:i]+(b,)+w[i+1:],k)for i in range(n)for b in range(k)if b!=w[i]):C['uniform w has a free neighbor']+=1
  else:
   C['w isolated from free']+=1
   if len(F0)<4:F0.append(x)
 assert all(len(V)==1 for V in D.values()),(k,n,next(V for V in D.values()if len(V)>1))
 print('canonical sparse local families',k,n,C,'isolated examples',F0,flush=True)
