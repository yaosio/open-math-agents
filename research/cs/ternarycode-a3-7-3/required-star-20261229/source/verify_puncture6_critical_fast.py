"""Independent full isometry verifier with distance-preserving row bijections.
For 8-tail atlas, avoids all n! permutations when distances already refute.
"""
from itertools import combinations,product
from collections import Counter
from math import factorial,prod
import sys,time
def prep(V):
 W=[tuple(x//3**j%3 for j in range(5,-1,-1)) for x in V];n=len(W)
 D=[[sum(a!=b for a,b in zip(x,y)) for y in W] for x in W]
 E=[(i,j) for i,j in combinations(range(n),2) if D[i][j]==2]
 assert all(D[i][j]>=2 for i,j in combinations(range(n),2))
 def color(skip):
  ee=[(i,j) for i,j in E if i!=skip and j!=skip]
  return any(all(c[i]!=c[j] for i,j in ee) for c in product(range(3),repeat=n))
 assert not color(-1) and all(color(i) for i in range(n))
 P=[]
 for j in range(6):
  P.append(tuple(sorted(sum(1<<i for i in range(n) if W[i][j]==a) for a in range(3) if any(w[j]==a for w in W))))
 P=tuple(sorted(P));sig=tuple(tuple(sorted(r)) for r in D)
 return D,P,sig,tuple(sorted(sig)),tuple(sorted(map(len,P)))
def automaps(A,B,first=False):
 D,P,S,I,J=A;E,Q,T,K,L=B
 if I!=K or J!=L:return 0
 n=len(D);p=[-1]*n;used=set();out=0
 def rec():
  nonlocal out
  if len(used)==n:
   R=tuple(sorted(tuple(sorted(sum(1<<p[i] for i in range(n) if m>>i&1) for m in b)) for b in P))
   if R==Q:out+=1;return first
   return False
  cand=[]
  for i in range(n):
   if p[i]<0:
    v=[j for j in range(n) if j not in used and S[i]==T[j] and all(p[k]<0 or D[i][k]==E[j][p[k]] for k in range(n))]
    if not v:return False
    cand.append((len(v),i,v))
  _,i,vs=min(cand)
  for j in vs:
   p[i]=j;used.add(j);done=rec();used.remove(j);p[i]=-1
   if done:return True
  return False
 rec();return out
t=time.monotonic();C=[]
for l in open(sys.argv[2]):
 k,o,*V=map(int,l.split());assert len(V)==k;A=prep(V)
 assert not any(automaps(A,B,True) for _,_,B in C)
 a=automaps(A,A)*prod(factorial(k) for k in Counter(A[1]).values())*prod(factorial(3-len(b)) for b in A[1]);assert a>0 and factorial(6)*factorial(3)**6//a==o
 C.append((k,o,A))
matched=set();num=0
for l in open(sys.argv[1]):
 k,*V=map(int,l.split());assert len(V)==k;A=prep(V);hits=[i for i,(_,_,B) in enumerate(C) if automaps(A,B,True)];assert len(hits)==1;matched.add(hits[0]);num+=1
assert len(matched)==len(C)
print('verified',num,'normalized',len(C),'canonical',sum(o for _,o,_ in C),'orbit supports','secs',time.monotonic()-t)
