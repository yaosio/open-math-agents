import random,collections
from slice_portfolio_controls import dist,adds
r=random.Random(9871);cnt=checks=0
for n in (2,3):
 N=1<<n;U=[(a,b)for a in range(2*n)for b in range(2*n)if a!=b];M=N-1
 for _ in range(60):
  A=r.sample(U,r.randrange(1,min(len(U),10)+1));a,b=r.randrange(1<<(2*n)),r.randrange(1<<(2*n));A0=A+adds(n,a);A1=A+adds(n,b)
  F=[dist(n,A0,x)for x in range(N)];R=[dist(n,A1,x)for x in range(N)];sc1=all(len(d)==N for d in R);d1=max(max(x.values())for x in R)
  full=A+[(2*n,e)for e in range(2*n)if a>>e&1]+[(2*n+1,e)for e in range(2*n)if b>>e&1]
  G=[sum(1<<(2*i+(u>>i&1))for i in range(n))|(1<<(2*n))for u in range(N)]
  for a in range(N):
   for b in range(N):
    threshold=r.randrange(2,3*N+3)
    bad=[0]*(2*n+1);good=[0]*(2*n+1);vals={}
    for x,d0 in F[a].items():
     for y,d1a in R[x].items():
      if b not in F[y]:continue
      d=d0+d1a+F[y][b]+2;vals[x,y]=d
      out=bad if d<threshold else good
      for p in range(2*n+1):
       if G[x]>>p&1:out[p]|=G[y]
    for p in range(2*n+1):
     for q in range(2*n+1):
      exact=min((d for (x,y),d in vals.items()if G[x]>>p&1 and G[y]>>q&1),default=999)
      assert bool((good[p]&~bad[p])>>q&1)==(threshold<=exact<999)
      if sc1 and exact<999:assert exact<=d1+2*n+2
      if r.random()<.002:
       # independently BFS on (state, exact pivot flip count)
       st=(a,0);Q=collections.deque([st]);D={st:0}
       while Q:
        s,k=Q.popleft()
        for u,e in (A1 if k==1 else A0):
         if s>>(u//2)&1!=u%2:continue
         w=(s&~(1<<(e//2)))|((e%2)<<(e//2));z=(w,k)
         if z not in D:D[z]=D[s,k]+1;Q.append(z)
        if k<2 and G[s]>>(p if k==0 else q)&1:
         z=(s,k+1)
         if z not in D:D[z]=D[s,k]+1;Q.append(z)
       assert D.get((b,2),999)==exact
       checks+=1
    cnt+=1
print(cnt,'all guarded-pair formula tests;',checks,'independent exactly-two-pivot BFS comparisons passed')
