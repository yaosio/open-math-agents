from itertools import product as P,permutations,combinations
F=list(P(range(3),repeat=2)); L=[[3*a+i for i in range(3)] for a in range(3)]+[[3*i+b for i in range(3)] for b in range(3)]; ls={frozenset(l) for l in L}
A=[tuple(3*((a*u+b*v+x)%3)+(c*u+d*v+y)%3 for u,v in F) for a,b,c,d in P(range(3),repeat=4) if (a*d-b*c)%3 for x,y in F]
inv={tuple(g[i] for i in (0,3,1)):tuple(g.index(i) for i in range(9)) for g in A}
D=[g for g in A if all(frozenset(g[i] for i in l) in ls for l in L)]
G=[(0,3,1)+r for r in permutations(set(range(9))-{0,3,1})]
G=[g for g in G if all(any(sum(F[g[i]][j] for i in l)%3 for j in (0,1)) for l in L)]
def can(g):
 return min(tuple(inv[a[:3]][i] for i in a) for d in D for a in [tuple(g[i] for i in d)])
R=sorted(set(map(can,G)));print('domain',len(D),'normalized',len(G),'orbits',len(R))
assert (len(D),len(G),len(R))==(72,340,8)
def bits(s):
 while s:
  b=s&-s;s-=b;yield b.bit_length()-1
for g in R:
 W=[p+t for p in F for t in P(range(3),repeat=4) if (3*((t[0]+t[2]+t[3])%3)+(t[1]+t[2]+2*t[3])%3)==g[F.index(p)]]
 A=[sum(1<<j for j,v in enumerate(W) if i!=j and sum(a!=b for a,b in zip(w,v))<3) for i,w in enumerate(W)];assert len(W)==81 and all(x.bit_count()==4 for x in A)
 maxub=0;n=0
 for i in range(3):
  row=sum(1<<j for j,w in enumerate(W) if w[0]==i);remaining=row;opts=[]
  while remaining:
   seen=remaining&-remaining;Q=list(bits(seen))
   for v in Q:
    x=A[v]&row&~seen;seen|=x;Q.extend(bits(x))
   assert seen.bit_count()==9;remaining&=~seen
   z=[sum(1<<v for v in x) for x in combinations(bits(seen),4) if not any(A[v]>>u&1 for u,v in combinations(x,2))]
   assert len(z)==9;opts.append(z)
  for z in P(*opts):
   s=sum(z);T=((1<<81)-1)^row
   for j in bits(s):T&=~A[j]
   assert T.bit_count()==30
   u=12
   while T:
    v=min(bits(T),key=lambda j:(A[j]&T).bit_count())
    if (A[v]&T).bit_count()>1:break
    T&=~((1<<v)|A[v]);u+=1
   m=T;k=0
   while m:
    v=(m&-m).bit_length()-1;m^=1<<v;x=A[v]&m
    if x:m^=x&-x;k+=1
   ub=u+T.bit_count()-k;n+=1;maxub=max(maxub,ub)
 assert n==2187 and maxub<=33
 print(g,n,maxub)
