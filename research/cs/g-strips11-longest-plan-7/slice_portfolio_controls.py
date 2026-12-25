import random,collections
r=random.Random(322)
def dist(n,A,s):
 D={s:0};q=collections.deque([s])
 while q:
  u=q.popleft()
  for p,e in A:
   if u>>(p//2)&1!=p%2:continue
   v=(u&~(1<<(e//2)))|((e%2)<<(e//2))
   if v not in D:D[v]=D[u]+1;q.append(v)
 return D
def adds(n,g):return [(e^1,e)for e in range(2*n)if g>>e&1]
cnt=check=0
for n in (2,3):
 N=1<<n;U=[(a,b)for a in range(2*n)for b in range(2*n)if a!=b];M=N-1
 for _ in range(100):
  A=r.sample(U,r.randrange(1,min(len(U),10)+1));a,b=r.randrange(1<<(2*n)),r.randrange(1<<(2*n));A0=A+adds(n,a);A1=A+adds(n,b)
  F=[dist(n,A0,x)for x in range(N)];R=[dist(n,A1,x)for x in range(N)];sc0=all(len(d)==N for d in F);sc1=all(len(d)==N for d in R)
  full=A+[(2*n,e)for e in range(2*n)if a>>e&1]+[(2*n+1,e)for e in range(2*n)if b>>e&1]
  for x in range(N):
   for y in range(N):
    z=r.randrange(2,2*N+1)
    vals=[F[x][u]+1+R[u][y]if u in F[x] and y in R[u]else 999 for u in range(N)]
    bad=[u for u,d in enumerate(vals)if d<z];good=[u for u,d in enumerate(vals)if z<=d<999]
    bor=0;band=N-1;gor=0;gand=N-1
    for u in bad:bor|=u;band&=u
    for u in good:gor|=u;gand&=u
    formula=bool(good and (not bad or (~bor&gor&(N-1)) or (band&~gand&(N-1))))
    actual=False
    for p in list(range(2*n))+[2*n]:
     v=min((d for u,d in enumerate(vals)if p==2*n or (u>>(p//2)&1)==p%2),default=999)
     actual|=z<=v<999
     if (sc0 or sc1) and v<999:assert v<=M+n+1
     # independently compare full graph for selected endpoints, not merely algebraic minimum.
     if r.random()<.02:
      got=dist(n+1,full+[(p,2*n+1)],x).get(y|N,999)
      assert got==v,(n,A,a,b,x,y,p,got,v)
      check+=1
    assert actual==formula,(n,vals,z)
    cnt+=1
print(cnt,'endpoint formula/strong-slice checks;',check,'ordinary full BFS comparisons passed')
