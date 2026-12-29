"""Exact finite path-cover signatures for a cubic base fragment (arbitrary port count)."""
import itertools as it

def sig(G, ports, n):
    # port ordering is explicit; a port may share an internal vertex with another.
    k=2*n; p=len(ports)
    E=[(a+n*z,b+n*z) for z in range(2) for a,b in G]+[(i,i+n) for i in range(n)]+[(ports[j]+n*z,k+p*z+j) for z in range(2) for j in range(p)]
    inc=[[i for i,e in enumerate(E) if v in e] for v in range(k)]
    assert all(len(x)==4 for x in inc)
    N=len(E); out={};nodes=0
    def pairings(A,c):
        g=[[] for _ in range(k+2*p)]
        for i,(a,b) in enumerate(E):
            if A[i]==c:g[a].append(b);g[b].append(a)
        seen=set();pairs=[]
        for v in range(k+2*p):
            if v in seen or not g[v]:continue
            todo=[v];seen.add(v);ends=[]
            for u in todo:
                if u>=k:ends.append(u-k)
                for w in g[u]:
                    if w not in seen:seen.add(w);todo.append(w)
            if len(ends)!=2:return None
            pairs.append(tuple(sorted(ends)))
        return tuple(sorted(pairs))
    def rec(A):
        nonlocal nodes
        nodes+=1
        while True:
            changed=False;best=None
            for row in inc:
                one=sum(A[i]==1 for i in row);free=[i for i in row if A[i]<0];need=2-one
                if need<0 or need>len(free):return
                if free:
                    if need in (0,len(free)):
                        for i in free:A[i]=int(need!=0)
                        changed=True
                    elif best is None or len(free)<len(best[0]):best=(free,need)
            if not changed:break
        if best is None:
            r=pairings(A,1);b=pairings(A,0)
            if r is not None and b is not None:out.setdefault((r,b),tuple(A))
            return
        free,need=best
        for one in it.combinations(free,need):
            B=A.copy();ss=set(one)
            for i in free:B[i]=int(i in ss)
            rec(B)
    rec([-1]*N)
    return out,nodes

def rungblock(l):
    # upper row 0..l-1; lower l..2*l-1; ports TL,BL,TR,BR
    E=[(i,i+l) for i in range(l)]+[(i,i+1) for i in range(l-1)]+[(i+l,i+1+l) for i in range(l-1)]
    return E,[0,l,l-1,2*l-1],2*l

if __name__=='__main__':
 base,_=sig(*rungblock(1))
 for l in [1,2,3]:
   S,n=sig(*rungblock(l));print(l,len(S),len(set(base)-set(S)),n)
