"""Full orbits of swap first two coordinates plus flip 1/2 in third.
All pair conflicts literal; structural cuts justified by normalized ball counts.
"""
from itertools import product,permutations
from cnf_counter import CNF
import sys
Y=list(product(range(3),repeat=4));L=list(permutations(range(3),2));O=[];G=[]
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
for y in Y:
 p=[];f=[]
 for a,b in L:p.append(len(O)+1);O.append(((a,b,1)+y,(b,a,2)+y))
 for a in range(3):f.append(len(O)+1);O.append(((a,a,0)+y,))
 G.append((p,f))
C=CNF(len(O))
for i,o in enumerate(O):
 for j,q in enumerate(O[:i]):
  if any(hd(a,b)<3 for a in o for b in q):C.add(-(i+1),-(j+1))
groups=[];bs=[];fs=[]
for p,f in G:
 P,F,U,V=[C.var() for _ in range(4)]
 for z,xs in ((P,p),(F,f)):
  for x in xs:C.add(-x,z)
  C.add(-z,*xs)
 C.add(-P,U);C.add(-F,U);C.add(-U,P,F)
 C.add(-V,P);C.add(-V,F);C.add(V,-P,-F)
 groups.append([U,P,V]);bs.append(P);fs.append(F)
C.exact_groups(groups,100);C.add(G[0][0][0])
for j in range(6):C.atmost([p[j] for p,f in G],9)
for j in range(3):C.atmost([f[j] for p,f in G],9)
for s in [1,2]:
 X=[j for j,(a,b) in enumerate(L) if (b-a)%3==s];C.add(C.count([p[j] for p,f in G for j in X],10))
C.add(C.count(bs,37));C.atmost(bs,40);C.add(C.count(fs,20));C.atmost(fs,26)
for i,y in enumerate(Y):
 nb=[j for j,z in enumerate(Y) if hd(y,z)==1]
 C.atmost([bs[i]]*4+[bs[j] for j in nb],6)
 C.atmost([fs[i]]+[fs[j] for j in nb],3)
 for s in [1,2]:
  X=[j for j,(a,b) in enumerate(L) if (b-a)%3==s]
  K=[G[j][0][k] for j in [i]+nb for k in X]
  C.atmost(K,3)
assert (C.n,len(C.C))==(37841,204206)
C.dump(sys.argv[1]);print('literal orbits',len(O),'vars',C.n,'clauses',len(C.C))
