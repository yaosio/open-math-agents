"""Two disjoint graphic spanning trees with at most one chosen pair per connector group.
Unweighted matroid intersection: partition matroid vs direct sum of two graphic matroids.
"""
from collections import deque,Counter
from itertools import product
import random,time

def pack(k,groups):
    # E item=(group, color, cycle u, cycle v, original option index)
    E=[];bygroup=[[] for _ in groups]
    for i,G in enumerate(groups):
        seen=set()
        for j,(u,v) in enumerate(G):
            if u==v:continue
            q=tuple(sorted((u,v)))
            if q in seen:continue
            seen.add(q)
            for c in (0,1):bygroup[i].append(len(E));E.append((i,c,u,v,j))
    I=set();target=2*(k-1)
    if not target:return []
    while len(I)<target:
        used={E[f][0]:f for f in I};G=[[[] for _ in range(k)] for _ in (0,1)]
        for f in I:
            _,c,u,v,_=E[f];G[c][u].append((v,f));G[c][v].append((u,f))
        # Forest path edges form the unique graphic circuit when adding an edge inside a component.
        forest={}
        for e,(_,c,u,v,_) in enumerate(E):
            if e in I:continue
            key=(c,min(u,v),max(u,v))
            if key in forest:continue
            par={u:None};Q=[u]
            for a in Q:
                if a==v:break
                for b,f in G[c][a]:
                    if b not in par:par[b]=(a,f);Q.append(b)
            if v not in par:forest[key]=None
            else:
                path=[];a=v
                while a!=u:a,f=par[a];path.append(f)
                forest[key]=path
        sources=[e for e,(group,*_) in enumerate(E) if group not in used]
        q=deque(sources);parent={e:None for e in sources};sink=None
        while q:
            e=q.popleft();group,c,u,v,_=E[e]
            if e in I: nxt=(f for f in bygroup[group] if f not in I)
            else:
                path=forest[c,min(u,v),max(u,v)]
                if path is None:sink=e;break
                nxt=path
            for f in nxt:
                if f not in parent:parent[f]=e;q.append(f)
        if sink is None:return None
        path=[];e=sink
        while e is not None:path.append(e);e=parent[e]
        I.symmetric_difference_update(path)
        assert len({E[f][0] for f in I})==len(I)
    ans=[E[f] for f in I]
    # Independent verification.
    for c in (0,1):
        P=list(range(k));cnt=0
        def root(i):
            while P[i]!=i:i=P[i]
            return i
        for _,z,u,v,_ in ans:
            if z!=c:continue
            a,b=root(u),root(v);assert a!=b;P[a]=b;cnt+=1
        assert cnt==k-1 and len({root(v) for v in range(k)})==1
    return ans

def brute(k,G):
    for p in product(*[[(a,b,c) for a,b in g if a!=b for c in (0,1)]+[None] for g in G]):
        valid=True
        for c in (0,1):
            P=list(range(k));cnt=0
            def rt(a):
                while a!=P[a]:a=P[a]
                return a
            for z in p:
                if z is None or z[2]!=c:continue
                a,b=map(rt,z[:2]);P[a]=b;cnt+=1
            if len({rt(a) for a in range(k)})!=1:valid=False;break
        if valid:return True
    return False

if __name__=='__main__':
    rng=random.Random(1015); t=time.monotonic();cnt=0
    for k in range(2,5):
        for it in range(100):
            G=[[(rng.randrange(k),rng.randrange(k)) for _ in range(rng.randint(1,3))] for _ in range(rng.randint(1,7))]
            a=pack(k,G);b=brute(k,G);assert (a is not None)==b,(k,G,a,b);cnt+=1
    print('exact random comparison',cnt,'sec',time.monotonic()-t)
