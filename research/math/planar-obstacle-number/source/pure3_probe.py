"""Small exploratory probes of ordered convex-cluster diagrams from PURE-3-DIR.
No lower bound for the abstract graph or all embeddings is claimed.
"""
from random import Random
from fractions import Fraction as F
from itertools import combinations,product
from time import perf_counter
from faces import Arrangement
from cover import minimum_cover
def planar_certificate(N,E):
    adj=[[] for _ in range(N)]
    for a,b in E:adj[a].append(b);adj[b].append(a)
    if any(not x for x in adj):return None
    seen={0};stack=[0]
    for u in stack:
        for v in adj[u]:
            if v not in seen:seen.add(v);stack.append(v)
    if len(seen)!=N or len(E)>3*N-6:return None
    target=2-N+len(E)
    for attempt in range(600):
        if attempt:
            for a in adj:rng.shuffle(a)
        loc=[{v:i for i,v in enumerate(a)} for a in adj]
        H=set();f=0
        for u in range(N):
            for v in adj[u]:
                if (u,v) in H:continue
                a,b=u,v;f+=1
                while (a,b) not in H:
                    H.add((a,b));a,b=b,adj[b][(loc[b][a]-1)%len(adj[b])]
        if f==target:return [a[:] for a in adj]
    return None
rng=Random(20261229)
def case(n):
    S=[]
    for c in range(3):
        hlist=sorted(rng.sample(range(-15,16),n))
        for h in hlist:
            l=rng.randrange(-15,10);r=rng.randrange(l+1,16)
            S.append((c,h,l,r))
    E=[]
    for u,v in combinations(range(3*n),2):
        a,b,l,r=S[u];c,d,L,R=S[v]
        if a==c:continue
        x=F(d-b,a-c)
        if l<=x<=r and L<=x<=R:E.append((u,v))
    rot=planar_certificate(3*n,E)
    return S,E if rot else None
def draw(n,E,sgn):
    order=[]
    for c in range(3):
        a=list(range(c*n,(c+1)*n))
        if sgn[c]:a.reverse()
        order.extend(a)
    P=[None]*(3*n)
    for pos,i in enumerate(order):
        # Big gap between classes: different layouts may have different face combinatorics.
        x=(pos//n)*20*n+pos%n
        P[i]=(x,x*x)
    return P
for n,goal in [(3,40),(4,30),(5,15)]:
    count=0;attempt=0;hist={};t=perf_counter();worst=None
    while count<goal and attempt<5000:
        attempt+=1;S,E=case(n)
        if not E:continue
        count+=1;best=999;values=[]
        for sgn in product((0,1),repeat=3):
            g=Arrangement(draw(n,E,sgn),E);s,meta=minimum_cover(g.incidence());v=len(s);values.append(v)
            best=min(best,v)
            if best==1:break
        hist[best]=hist.get(best,0)+1
        if worst is None or best>worst[0]:
            worst=(best,S,E,values);print('new worst',n,worst,flush=True)
    print('n_per_class',n,'planar connected accepted',count,'attempts',attempt,'best-covers',hist,'seconds',perf_counter()-t,flush=True)
