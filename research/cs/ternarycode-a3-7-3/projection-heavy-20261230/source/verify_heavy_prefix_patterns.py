"""Exact enumeration of heavy prefix sets: min prefix distance>=2
(sibling heavy impossible) and each ternary parity plane cap4."""
from itertools import product
from collections import Counter
W=list(product(range(3),repeat=3));D=lambda a,b:sum(x!=y for x,y in zip(a,b))
A=[sum(1<<j for j,v in enumerate(W) if D(w,v)>=2) for w in W]
planes=[sum(1<<j for j,w in enumerate(W) if (w[0]+a*w[1]+b*w[2])%3==c) for a,b,c in product((1,2),(1,2),range(3))]
H=Counter();nodes=0;examples={}
def go(P,S):
 global nodes
 nodes+=1;k=S.bit_count();H[k]+=1
 examples.setdefault(k,S)
 while P:
  b=P&-P;P^=b;i=b.bit_length()-1;q=S|b
  if any((q&m).bit_count()>4 for m in planes):continue
  go(P&A[i],q)
go((1<<27)-1,0);print('heavy patterns',dict(sorted(H.items())),'nodes',nodes,'maximum',max(H))
for k in sorted(examples)[-2:]:print(k,[W[i] for i in range(27) if examples[k]>>i&1])
