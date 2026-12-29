"""Complete exact weighted prefix-catalog enumeration for six-coordinate cyclic symmetry."""
from itertools import product,combinations
from collections import Counter
seen=set();O=[]
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
for p in product(range(3),repeat=6):
 if p in seen:continue
 o=tuple(sorted({p[k:]+p[:k] for k in range(6)}));seen.update(o)
 if all(hd(a,b)>=3 for a,b in combinations(o,2)):O.append(o)
W=list(map(len,O));A=[sum(1<<j for j,q in enumerate(O) if all(hd(a,b)>=3 for a in o for b in q)) for o in O];B=[sum(1<<j for j,q in enumerate(O) if all(hd(a,b)>=2 for a in o for b in q)) for o in O]
allbits=(1<<len(O))-1;out=[];N=0
def rec(P,w,S,C):
 global N
 N+=1
 if w>=30:out.append((w,S,C))
 if not P:return
 order=[];bounds=[];q=P;cap=0
 while q:
  z=q;cl=[]
  while z:
   b=z&-z;i=b.bit_length()-1;cl.append(i);z-=b;q-=b;z&=~A[i]
  cap+=max(W[i] for i in cl)
  for i in cl:order.append(i);bounds.append(cap)
 for i,b in reversed(list(zip(order,bounds))):
  if w+b<30:return
  rec(P&A[i],w+W[i],S|(1<<i),C&B[i]);P&=~(1<<i)
rec(allbits,0,0,allbits)
assert len(O)==82 and len(out)==3006 and max(w for w,s,c in out)==35
assert Counter(w for w,s,c in out)=={30:1608,31:852,32:342,33:180,34:12,35:12}
out.sort(reverse=True);pairs=checks=0
for i,(a,X,CX) in enumerate(out):
 if a+2*a<100:break
 for j in range(i+1,len(out)):
  b,Y,CY=out[j]
  if a+2*b<100:break
  if Y&~CX:continue
  pairs+=1;allow=CX&CY
  for c,Z,CZ in out[j+1:]:
   if a+b+c<100:break
   checks+=1;assert Z&~allow
assert (N,pairs,checks)==(24409,24,5938)
print('VERIFIED no 100 code invariant under six-coordinate rotation; orbits',len(O),'catalog',len(out),'max slice',max(w for w,s,c in out),'pairs',pairs,'checks',checks)
