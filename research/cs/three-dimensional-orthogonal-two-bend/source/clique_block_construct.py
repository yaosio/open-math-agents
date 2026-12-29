"""Construct a two-bend drawing for any max-degree-six graph whose vertices
all lie in K6 cliques. The finite gadgets and exact verifiers are archived.
The quotient 2-factorization uses Eulerian orientation and bipartite matching.
"""
import itertools as it, json, pathlib
from free_bend_order import Edge, verify
from sweep_verify import sweep_verify

def factors(N,Q):
    adj=[[] for _ in range(N)]
    for i,(a,b) in enumerate(Q):
        adj[a].append((i,0));adj[b].append((i,1))
    assert all(len(x)==6 for x in adj)
    used=set();orient=[None]*len(Q)
    for a in range(N):
        v=a
        while adj[v]:
            i,k=adj[v].pop()
            if i in used:continue
            assert Q[i][k]==v
            used.add(i);orient[i]=k;v=Q[i][1-k]
        assert v==a
    assert len(used)==len(Q)
    out=[[] for _ in range(N)]
    for i,k in enumerate(orient):out[Q[i][k]].append(i)
    assert all(len(x)==3 for x in out)
    signs={};fac={}
    for f in range(3):
        mate=[None]*N
        def augment(a,seen):
            for i in out[a]:
                b=Q[i][1-orient[i]]
                if b in seen:continue
                seen.add(b)
                if mate[b] is None or augment(Q[mate[b]][orient[mate[b]]],seen):
                    mate[b]=i;return True
            return False
        for a in range(N):assert augment(a,set())
        successor={Q[i][orient[i]]:i for i in mate}
        for i in mate:out[Q[i][orient[i]]].remove(i);fac[i]=f
        while successor:
            start=next(iter(successor));a=start;cyc=[]
            while a in successor:
                i=successor.pop(a);cyc.append(i);a=Q[i][1-orient[i]]
            assert a==start
            if len(cyc)%2==0:
                for j,i in enumerate(cyc):signs[i]=((-1)**j,)*2
            else:
                i=cyc[0];a,b=Q[i]
                signs[i]=(1,-1) if a<=b else (-1,1)
                s=signs[i][orient[i]]
                for j,i in enumerate(cyc[1:]):signs[i]=(s*(-1)**j,)*2
    return fac,signs

def construct(n,es):
    es=sorted(tuple(sorted(e)) for e in es);assert len(es)==len(set(es))
    adj=[set() for _ in range(n)]
    for a,b in es:assert a!=b;adj[a].add(b);adj[b].add(a)
    assert max(map(len,adj),default=0)<=6
    cliques=set()
    for v in range(n):
        for S in it.combinations(adj[v],5):
            if all(b in adj[a] for a,b in it.combinations(S,2)):cliques.add(frozenset((v,*S)))
    blocks=[]
    for C in sorted(cliques,key=lambda c:tuple(sorted(c))):
        joined=[B for B in blocks if B&C]
        blocks=[B for B in blocks if not B&C]
        blocks.append(set(C).union(*joined))
    blocks=[sorted(B) for B in blocks];assert sorted(sum(blocks,[]))==list(range(n))
    bid={v:i for i,B in enumerate(blocks) for v in B}
    B=len(blocks);typ=[]
    for vs in blocks:
        missing=[(a,b) for a,b in it.combinations(vs,2) if b not in adj[a]]
        assert (len(vs),len(missing)) in [(6,0),(7,0),(7,1)]
        typ.append('6' if len(vs)==6 else '7e' if missing else '7')
    ext=[(a,b) for a,b in es if bid[a]!=bid[b]]
    incident=[[] for _ in blocks]
    for e,(a,b) in enumerate(ext):incident[bid[a]].append((e,0));incident[bid[b]].append((e,1))
    for j,t in enumerate(typ):assert len(incident[j]) <= {'6':6,'7e':2,'7':0}[t]
    Q=[];qpaths=[];unused=set(range(len(ext)));stub=B
    for j,t in enumerate(typ):
        if t!='6':continue
        for e,k in incident[j]:
            if e not in unused:continue
            path=[];a=j
            while True:
                assert e in unused and bid[ext[e][k]]==a
                unused.remove(e);path.append((e,k));a=bid[ext[e][1-k]]
                if typ[a]=='6':
                    Q.append((j,a));qpaths.append(path);break
                assert typ[a]=='7e'
                nxt=[(f,h) for f,h in incident[a] if f!=e]
                if not nxt:
                    Q.append((j,stub));qpaths.append(path);stub+=1;break
                e,k=nxt[0]
    N=stub
    real=len(Q);Q+= [(a+N,b+N) for a,b in Q]
    degree=[0]*N
    for a,b in Q[:real]:degree[a]+=1;degree[b]+=1
    Q += [(a,a+N) for a in range(N) for _ in range(6-degree[a])]
    fac,signs=factors(2*N,Q)
    keys={};slots=[[] for _ in blocks];bsign={}
    def score(q,k):
        a,b=Q[q];s=signs[q]
        cat=0 if s==(-1,-1) else 2 if s==(1,1) else 1
        m=4*(a+b)
        if a==b and cat==1:m+=s[k]
        return (0 if fac[q]==0 else 1,cat,m)
    for q,(a,b) in enumerate(Q):
        path=qpaths[q] if q<real else None
        s=signs[q]
        if path:
            for h,(e,k) in enumerate(path):
                role=1 if h==len(path)-1 else 0
                if len(path)==1:assert a!=b
                keys[e]=(*score(q,role),q,h)
            chain_sign=s[0] if b>=B or s[0]==s[1] else 1
            for h,(e,k) in enumerate(path):
                c=bid[ext[e][1-k]]
                if typ[c]=='7e':bsign[c]=chain_sign
        for k,c in enumerate((a,b)):
            if c>=B or typ[c]!='6':continue
            if path:
                e,j=path[0] if k==0 else path[-1]
                terminal=ext[e][j if k==0 else 1-j]
                key=keys[e]
            else:
                terminal=None;key=(*score(q,k),q,k)
            slots[c].append((key,s[k],terminal))
    for e in unused:
        keys[e]=(2,0,0,e,0)
        for v in ext[e]:bsign[bid[v]]=1
    for c,t in enumerate(typ):
        if t!='6':continue
        assert len(slots[c])==6
        taken={v for _,_,v in slots[c] if v is not None}
        free=iter(v for v in blocks[c] if v not in taken)
        slots[c]=[(k,s,next(free) if v is None else v) for k,s,v in sorted(slots[c])]
        assert [s for _,s,_ in slots[c]]==[-1,1,-1,-1,1,1]
    keyset=set(keys.values())|{k for c in range(B) for k,_,_ in slots[c]}
    rank={k:100*(i+1) for i,k in enumerate(sorted(keyset))}
    ex={e:rank[k] for e,k in keys.items()}
    cert=json.load(open(pathlib.Path(__file__).resolve().parent.parent/'certificates/k6-balanced-rays.json'))
    P6=cert['pos'];R6={uv:r for uv,r in zip(it.combinations(range(6),2),cert['routes'])}
    P7=[[2,2,2],[1,3,3],[3,3,1],[3,1,3],[3,4,5],[4,5,3],[5,3,4]]
    bends=[
      ((1,2,2),(1,3,2)),((2,2,1),(3,2,1)),((2,1,2),(2,1,3)),((2,4,2),(2,4,5)),((4,2,2),(4,5,2)),((2,2,4),(5,2,4)),
      ((0,3,3),(0,3,1)),((1,0,3),(3,0,3)),((1,3,5),(3,3,5)),((1,6,3),(4,6,3)),((2,3,3),(2,3,4)),
      ((3,3,0),(3,1,0)),((3,3,2),(3,4,2)),((3,5,1),(3,5,3)),((6,3,1),(6,3,4)),
      ((3,1,6),(3,4,6)),((3,2,3),(4,2,3)),((5,1,3),(5,3,3)),
      ((3,5,5),(4,5,5)),((5,4,5),(5,3,5)),((5,5,3),(5,5,4))]
    R7={uv:list(zip([P7[uv[0]],c,d],[c,d,P7[uv[1]]])) for uv,(c,d) in zip(it.combinations(range(7),2),bends)}
    pos=[None]*n;routes={};port={}
    order=sorted(range(B),key=lambda c:(typ[c]!='7e',c))
    height={c:100*i for i,c in enumerate(order)}
    for c,vs in enumerate(blocks):
        t=typ[c];anchors={};ray={}
        if t=='6':
            P,R=P6,R6
            perm=dict(zip([5,1,4,3,0,2],[v for _,_,v in slots[c]]))
            for k,s,v in slots[c]:
                l=next(i for i in perm if perm[i]==v)
                anchors[P[l][0]]=rank[k];ray[v]=s
        elif t=='7':
            P,R=P7,R7;perm=dict(enumerate(vs))
        else:
            sign=bsign.get(c,1)
            trans=lambda z:(z[1],z[0],sign*z[2])
            P=[trans(p) for p in P7];R={uv:[(trans(a),trans(b)) for a,b in r] for uv,r in R7.items() if uv!=(3,4)}
            missing=next((a,b) for a,b in it.combinations(vs,2) if b not in adj[a])
            edge_at={ext[e][k]:ex[e] for e,k in incident[c]}
            ts=sorted(missing,key=lambda v:edge_at.get(v,-100))
            perm={3:ts[0],4:ts[1]}
            perm.update(zip([0,1,2,5,6],[v for v in vs if v not in missing]))
            for l in (3,4):
                v=perm[l];anchors[P[l][0]]=edge_at.get(v,-100 if l==3 else 100*(len(rank)+2))
                ray[v]=sign
            if not edge_at:anchors={1:-100,4:100}
        X=sorted({p[0] for p in P}|{p[0] for r in R.values() for seg in r for p in seg})
        assert all(a<b for a,b in zip([anchors[x] for x in sorted(anchors)],[anchors[x] for x in sorted(anchors)][1:]))
        xm={};last=min(anchors.values(),default=0)-len(X)-1
        for x in X:
            if x in anchors:assert last<anchors[x];last=anchors[x]
            else:last+=1
            xm[x]=last
        T=lambda p:(xm[p[0]],100*c+p[1],height[c]+p[2]+10)
        for l,v in perm.items():pos[v]=T(P[l])
        port.update(ray)
        for (i,j),r in R.items():
            a,b=perm[i],perm[j];rr=[(T(p),T(q)) for p,q in r]
            if a>b:a,b=b,a;rr=[(q,p) for p,q in rr[::-1]]
            routes[a,b]=rr
    for e,(a,b) in enumerate(ext):
        p,q=pos[a],pos[b];assert p[0]==q[0]==ex[e]
        s,t=port[a],port[b]
        if s==t:z=100*B+50 if s==1 else -50
        else:
            lo,hi=(a,b) if s==1 else (b,a)
            assert height[bid[lo]]<height[bid[hi]]
            z=height[bid[lo]]+50
        r=(p[0],p[1],z);u=(q[0],q[1],z)
        routes[a,b]=[(p,r),(r,u),(u,q)]
    assert set(routes)==set(es)
    R=[routes[e] for e in es]
    E=[Edge(*e,tuple(next(k for k in range(3) if a[k]!=b[k]) for a,b in r)) for e,r in zip(es,R)]
    assert sweep_verify(pos,E,R) and verify(pos,E,R)
    return pos,E,R

def test():
    types=['6','6','6','7e','7e','7e','7e','7e','7e','7e','7e','7']
    es=[];n=0;free=[]
    for t in types:
        k=int(t[0]);B=list(range(n,n+k));n+=k
        es.extend(e for e in it.combinations(B,2) if t!='7e' or e!=(B[0],B[1]))
        free.append(B[:] if t=='6' else B[:2] if t=='7e' else [])
    def connect(a,b):es.append((free[a].pop(0),free[b].pop(0)))
    for a,b in [(0,1),(0,1),(1,2),(2,0),(0,3),(3,0),(1,4),(4,5),(6,7),(7,8),(8,6),(9,10)]:connect(a,b)
    p,E,R=construct(n,es)
    print('verified mixed edge-case graph',n,len(es))
if __name__=='__main__':test()
