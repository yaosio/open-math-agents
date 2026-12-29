"""Precompute deletion intersections from exact projected radius-one constraints."""
from itertools import product,combinations
from collections import Counter
import time,tarfile
F=list(product(range(3),repeat=5));ix={w:i for i,w in enumerate(F)}
N=[set(j for j in range(243) if sum(a!=b for a,b in zip(F[i],F[j]))==1) for i in range(243)]
B=[n|{i} for i,n in enumerate(N)]
def prune(P):
 P=set(P);out=sorted(set(range(243))-P);bb=[len(P&b) for b in B];nn=[len(P&n) for n in N];bits={x:1<<i for i,x in enumerate(sorted(P))};allmask=(1<<len(P))-1
 oldballs=[sum(bits[x] for x in b&P) for b in B]
 oldnei=[sum(bits[x] for x in n&P) for n in N]
 assert all(x<=9 for x in bb) and all(nn[x]<=4 for x in P)
 count=0;allowed={};ps=sorted(P);hist=Counter()
 for x,y in combinations(out,2):
  mask=allmask
  for c in B[x]|B[y]:
   m=bb[c]+int(x in B[c])+int(y in B[c]);n=nn[c]+int(x in N[c])+int(y in N[c])
   if m>10:mask=0;break
   if m==10:mask&=oldballs[c]
   if c in P or c==x or c==y:
    if n>5:mask&=bits.get(c,0)
    elif n==5:mask&=oldnei[c]|bits.get(c,0)
   if not mask:break
  count+=mask.bit_count();hist[mask.bit_count()]+=1
  if mask!=allmask:allowed[x,y]=[ps[i] for i in range(len(ps)) if mask>>i&1]
 return count,allowed,hist
if __name__=='__main__':
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  for name in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
   W=[tuple(map(int,l)) for l in tar.extractfile(name).read().decode().splitlines() if len(l)==7]
   for coords in list(combinations(range(7),2))[:3]:
    P={ix[tuple(w[i] for i in range(7) if i not in coords)] for w in W}
    t=time.monotonic();n,a,h=prune(P)
    print(name,coords,'raw',99*144*143//2,'remaining',n,'clause pairs',len(a),'banned',h[0],'seconds',time.monotonic()-t,flush=True)
