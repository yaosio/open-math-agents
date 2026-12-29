"""Exact two-factor boundary signatures of three-port cubic fragments.
Internal prism edges ordinary; boundary stubs indexed 0..2 in each layer.
No internal monochromatic cycles permitted, every vertex degree two each color.
"""
import itertools as it
from collections import Counter

def signatures(G,ports):
    n=max(max(e) for e in G)+1; assert len(ports)==3
    E=[(a+n*z,b+n*z) for z in range(2) for a,b in G]+[(i,i+n) for i in range(n)]+[(ports[j]+n*z,2*n+3*z+j) for z in range(2) for j in range(3)]
    inc=[[i for i,e in enumerate(E) if v in e] for v in range(2*n)]
    assert all(len(x)==4 for x in inc)
    N=len(E); stub=N-6; out=set(); nodes=0
    def pairings(assign,c):
        g=[[] for _ in range(2*n+6)]
        for i,(a,b) in enumerate(E):
            if assign[i]==c:g[a].append(b);g[b].append(a)
        seen=set();p=[]
        for v in range(2*n+6):
            if v in seen or not g[v]: continue
            q=[v];seen.add(v);end=[]
            for u in q:
                if u>=2*n:end.append(u-2*n)
                for w in g[u]:
                    if w not in seen:seen.add(w);q.append(w)
            if len(end)!=2:return None
            p.append(tuple(sorted(end)))
        return tuple(sorted(p))
    def rec(A):
        nonlocal nodes
        nodes+=1
        while True:
            changed=False;best=None
            for row in inc:
                one=sum(A[i]==1 for i in row); free=[i for i in row if A[i]<0]; need=2-one
                if need<0 or need>len(free):return
                if free:
                    if need in (0,len(free)):
                        for i in free:A[i]=int(need!=0)
                        changed=True
                    elif best is None or len(free)<len(best[0]):best=(free,need)
            if not changed:break
        if best is None:
            p=pairings(A,1);q=pairings(A,0)
            if p is not None and q is not None and sorted([len(p),len(q)])==[1,2]:
                if len(p)==2:p,q=q,p
                out.add((p[0],q))
            return
        free,need=best
        for one in it.combinations(free,need):
            B=A.copy();ss=set(one)
            for i in free:B[i]=int(i in ss)
            rec(B)
    rec([-1]*N)
    return out,nodes

def cap(G,v):
    ports=[b if a==v else a for a,b in G if v in (a,b)]
    vs=sorted({u for e in G for u in e}-{v});mp={u:i for i,u in enumerate(vs)}
    return [(mp[a],mp[b]) for a,b in G if v not in (a,b)],[mp[u] for u in ports]

def type_summary(S):
    # cap-compatible: smaller color uses one in each layer, larger makes two cross-layer paths
    cross=[(r,b) for r,b in S if r[0]<3<=r[1] and all(i<3<=j for i,j in b)]
    return dict(total=len(S),cross=len(cross),distinct=sum(i!=j-3 for (i,j),_ in cross),equal=sum(i==j-3 for (i,j),_ in cross),cross_exit_counts=Counter(r for r,b in cross))

def ladder(k):
    return [(i,(i+1)%k) for i in range(k)]+[(i+k,(i+1)%k+k) for i in range(k)]+[(i,i+k) for i in range(k)]
if __name__=='__main__':
 for name,G in [('K4',list(it.combinations(range(4),2))),('cube',ladder(4)),('prism3',ladder(3)),('prism5',ladder(5)),('petersen',[(i,(i+1)%5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]+[(i,i+5) for i in range(5)])]:
    S,n=signatures(*cap(G,0));print(name,n,type_summary(S),flush=True)
