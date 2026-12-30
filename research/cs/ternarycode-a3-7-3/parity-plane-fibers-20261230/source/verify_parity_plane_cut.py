"""Exact small prerequisites for at-most-five-heavy parity-plane theorem."""
from itertools import product,combinations
from collections import Counter
V=list(product(range(3),repeat=4));D=[[sum(a!=b for a,b in zip(x,y)) for y in V] for x in V]
A=[sum(1<<j for j in range(81) if D[i][j]>=3) for i in range(81)];B=[sum(1<<j for j in range(81) if D[i][j]>=2) for i in range(81)]
def enum(P,k,S=0):
 if k==0:yield S;return
 while P.bit_count()>=k:
  q=P&-P;P^=q;i=q.bit_length()-1;yield from enum(P&A[i],k-1,S|q)
H=Counter()
for S in enum(A[0],5,1):
 P=(1<<81)-1
 for i in range(81):
  if S>>i&1:P&=B[i]
 H[sum(1 for _ in enum(P,6))]+=1
assert H=={0:832,2:96};print('anchored six-word fibers, neighbor-six clique counts',dict(H))
W=list(product(range(3),repeat=3))
for b,c,d in product((1,2),(1,2),range(3)):
 P=[x for x in W if (x[0]+b*x[1]+c*x[2])%3==d];O=[x for x in W if x not in P]
 T=[tuple(i for i,v in enumerate(P) if sum(a!=b for a,b in zip(x,v))==1) for x in O]
 assert len(P)==9 and len(O)==18 and all(len(u)==3 for u in T) and len(set(T))==18
 assert Counter(i for t in T for i in t)==Counter({i:6 for i in range(9)})
 assert all(sum(a!=b for a,b in zip(P[i],P[j]))==2 for t in T for i,j in combinations(t,2))
print('all12 parity plane neighbor structures verified')
from itertools import combinations
P=[x for x in W if sum(x)%3==0];O=[x for x in W if sum(x)%3!=0]
T=[{i for i,v in enumerate(P) if sum(a!=b for a,b in zip(x,v))==1} for x in O]
bad=[];good=[];H=Counter()
for I in combinations(range(9),5):
 U=[j for j,m in enumerate(T) if not set(I)&m];H[len(U)]+=1
 if len(U)<2:bad.append(set(I))
 else:
  assert len(U)==2 and sum(a!=b for a,b in zip(O[U[0]],O[U[1]]))==2
  good.append((I,U))
assert H=={0:45,1:54,2:27}
assert all(any(q<=set(I) for q in bad) for I in combinations(range(9),6))
print("five-heavy geometry",dict(H),"all6 subsets contain forbidden5")
