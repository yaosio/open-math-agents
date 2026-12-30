from itertools import product,combinations
from random import Random
V=list(product(range(3),repeat=7));rng=Random(373)
T={}
for a,b in product(range(-48,49),repeat=2):
 if (a+b)%3==1:
  f=(a*a-a*b+b*b-1)//3;k=(a%36,b%36)
  T[k]=min(T.get(k,10**9),f)
assert len(T)==432 and 2*max(3*f+1 for f in T.values())<49**2
for _ in range(3):
 W=rng.sample(V,100);X=[tuple(0 if a==0 else 1 if a==1 else -1 for a in w) for w in W]
 N=[sum(v[i]==0 for v in X) for i in range(7)]
 M=[sum(v[i] for v in X) for i in range(7)]
 P={(i,j):sum(v[i]*v[j] for v in X) for i,j in combinations(range(7),2)}
 Z={(i,j):sum(v[i]*(v[j]==0) for v in X) for i in range(7) for j in range(7) if i!=j}
 Q={c:sum(v[c[0]]*v[c[1]]*v[c[2]] for v in X) for c in combinations(range(7),3)}
 for a in V:
  I=[i for i,x in enumerate(a) if x];sg={i:1 if a[i]==1 else -1 for i in I};k=len(I)
  A=(-1)**k*(100-3*(sum(N[i] for i in I)+sum(sg[i]*sg[j]*P[i,j] for i,j in combinations(I,2))))
  B=(-1 if k%2==0 else 1)*(sum(sg[i]*M[i] for i in I)-3*(sum(sg[i]*Z[i,j] for i in I for j in I if i!=j)+sum(sg[i]*sg[j]*sg[l]*Q[i,j,l] for i,j,l in combinations(I,3))))
  inv=pow(pow(2,k,9),-1,9);U=(A+B)*inv%9;VV=2*B*inv%9
  n=[0,0,0]
  for w in W:n[sum(x*y for x,y in zip(a,w))%3]+=1
  u,v=n[0]-n[2],n[1]-n[2]
  assert (U,VV)==(u%9,v%9)
  f=(u*u-u*v+v*v-1)//3;assert f>=T[u%36,v%36]
print('independent direct projection versus low-order mod9 expansion',3*2187,'coefficients; complete mod36 nearest-lattice table',len(T),'max',max(T.values()))
