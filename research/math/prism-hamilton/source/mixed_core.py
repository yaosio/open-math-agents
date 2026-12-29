"""Exact mixed-cycle compression for Hamilton decompositions of cubic prisms.
Test all even cycle families and compare against independent full prism colorings on tiny graphs.
"""
from itertools import combinations,product
from collections import Counter,defaultdict
import time,subprocess,random
from connector_packing import pack

def graph(G):
    n=1+max(max(e) for e in G); adj=[[] for _ in range(n)]
    for i,(u,v) in enumerate(G):adj[u].append((v,i));adj[v].append((u,i))
    assert all(len(a)==3 for a in adj);return n,adj

def even_cycles(G,maxlen=None):
    n,A=graph(G);cycles=[]
    for a in range(n):
        def dfs(path,bits):
            for v,_ in A[path[-1]]:
                if v==a and len(path)>=4 and len(path)%2==0 and path[1]<path[-1]:cycles.append((bits,tuple(path)))
                elif v>a and not bits>>v&1 and (maxlen is None or len(path)<maxlen):dfs(path+[v],bits|1<<v)
        dfs([a],1<<a)
    return cycles

def families(G):
    C=even_cycles(G)
    def rec(start,bits,chosen):
        if chosen:yield tuple(chosen)
        for j in range(start,len(C)):
            g,c=C[j]
            if not g&bits:yield from rec(j+1,bits|g,chosen+[c])
    yield from rec(0,0,[])

def core(G,C):
    n,A=graph(G);S={v for c in C for v in c}; mixed={tuple(sorted((u,c[(i+1)%len(c)]))) for c in C for i,u in enumerate(c)}
    assert S and len(mixed)==len(S)
    U=set(range(n))-S; seen=set();choices=[]; comps=[]
    # Edges between S vertices that aren't mixed: fixed connector.
    for i,(u,v) in enumerate(G):
        if u in S and v in S and tuple(sorted((u,v))) not in mixed:choices.append([(u,v,(i,))])
    for root in sorted(U):
        if root in seen:continue
        Q=[root];seen.add(root);ports=[];nedges=0
        for u in Q:
            for v,e in A[u]:
                if v in S:ports.append((u,v,e))
                else:
                    nedges+=1
                    if v not in seen:seen.add(v);Q.append(v)
        nedges//=2
        if nedges>len(Q):return None
        comps.append((Q,ports,nedges))
        if nedges==len(Q):continue
        opts=[]
        for (a,u,eu),(b,v,ev) in combinations(ports,2):
            prev={a:None};todo=[a]
            for p in todo:
                if p==b:break
                for q,e in A[p]:
                    if q in U and q not in prev:prev[q]=(p,e);todo.append(q)
            path=[ev];cur=b
            while cur!=a:cur,e=prev[cur];path.append(e)
            path.append(eu);opts.append((u,v,tuple(path)))
        choices.append(opts)
    return S,mixed,comps,choices

def conn(S,edges):
    P={v:v for v in S}
    def find(v):
        while P[v]!=v:v=P[v]
        return v
    for a,b in edges:
        a,b=find(a),find(b)
        if a!=b:P[a]=b
    return all(find(v)==find(next(iter(S))) for v in S)

def solve_core(G,C,stats=None):
    n,A=graph(G);data=core(G,C)
    if data is None:return None
    S,mixed,comps,choices=data
    if len(choices)<2*(len(C)-1):return None
    V=S|{v+n for v in S}
    cy={v:i for i,c in enumerate(C) for v in c}
    packs=pack(len(C),[[(cy[u],cy[v]) for u,v,_ in q] for q in choices])
    if packs is None:
        if stats is not None:stats['packing_excluded']+=1
        return None
    if len(choices)==2*(len(C)-1):
        if stats is not None:stats['tight_solved']+=1
        opts=[None]*len(choices);colors=[None]*len(choices)
        for group,c,u,v,j in packs:opts[group]=choices[group][j];colors[group]=c
        assert all(x is not None for x in opts)
        return tuple(opts),tuple(colors),(0,)*len(C)
    # Every connector has endpoints at distinct S ports. Rung detours from leftovers collapse.
    for opt in product(*choices):
        for phase0 in product((0,1),repeat=len(C)-1):
            phase=(0,)+phase0;red=[];blue=[]
            for c,p in zip(C,phase):
                for i,u in enumerate(c):
                    v=c[(i+1)%len(c)];z=(i+p)%2;red.append((u+n*z,v+n*z));blue.append((u+n*(1-z),v+n*(1-z)))
            for colors in product((0,1),repeat=len(opt)):
                if stats is not None:stats['core_branches']+=1
                re=red.copy();be=blue.copy();R=set();B=set()
                for (u,v,_),col in zip(opt,colors):
                    E,T=(re,R) if col else (be,B);E.extend(((u,v),(u+n,v+n)));T.update((u,v))
                re.extend((u,u+n) for u in S-R);be.extend((u,u+n) for u in S-B)
                if conn(V,re) and conn(V,be):return opt,colors,phase
    return None

def reconstruct(G,C,witness,require_connected=True,outer_blue=None):
    n,A=graph(G);S,mixed,comps,choices=core(G,C); opt,colors,phase=witness
    colored={};used=set();idx={tuple(sorted(e)):i for i,e in enumerate(G)}
    # Mixed edges encoded by opposite layer bits; other edges by two equal bits.
    for c,p in zip(C,phase):
        for i,u in enumerate(c):
            v=c[(i+1)%len(c)];z=(i+p)%2;colored[idx[tuple(sorted((u,v)))]]=2 if z else 1
    for (u,v,path),col in zip(opt,colors):
        for e in path:colored[e]=3*col;used.add(e)
    def branch(u,parent,col,U):
        nxt=[(v,e) for v,e in A[u] if e!=parent]
        assert len(nxt)==2
        # An outer excursion not directly on the through path may prescribe its final stub blue.
        if outer_blue is not None and any(v==outer_blue for v,e in nxt):
            nxt.sort(key=lambda ve: (ve[0]!=outer_blue) if col==0 else (ve[0]==outer_blue))
        for i,(v,e) in enumerate(nxt):
            assert e not in colored; cc=col if i==0 else 1-col;colored[e]=3*cc
            if v in U:branch(v,e,cc,U)
    for Q,ports,num in comps:
        U=set(Q)
        if num<len(Q):
            # Root at chosen through path and color other branches oppositely.
            P=[v for v in Q if any(e in used for _,e in A[v])]
            for u in P:
                path=[e for _,e in A[u] if e in used];assert len(path)==2;col=colored[path[0]]//3
                for v,e in A[u]:
                    if e in used:continue
                    assert e not in colored;colored[e]=3*(1-col)
                    if v in U:branch(v,e,1-col,U)
        else:
            # Find unique cycle by peeling leaves.
            prior=set(colored)
            Q0=set(Q);d={v:sum(w in Q0 for w,_ in A[v]) for v in Q0};todo=[v for v in Q0 if d[v]<=1]
            for u in todo:
                Q0.remove(u)
                for v,_ in A[u]:
                    if v in Q0:
                        d[v]-=1
                        if d[v]==1:todo.append(v)
            a=min(Q0);c=[a]
            while True:
                nxt=[v for v,_ in A[c[-1]] if v in Q0 and (len(c)==1 or v!=c[-2])];v=nxt[0]
                if v==a: break
                c.append(v)
            es=[idx[tuple(sorted((u,c[(i+1)%len(c)])))] for i,u in enumerate(c)]
            cs=[1]+[0]*(len(es)-1)
            for e,col in zip(es,cs):colored[e]=3*col
            for i,u in enumerate(c):
                prev=cs[i-1];nex=cs[i];col=1-prev if prev==nex else prev
                for v,e in A[u]:
                    if e in es:continue
                    assert e not in colored;colored[e]=3*col
                    if v in U:branch(v,e,col,U)
            if outer_blue is not None:
                outer_stub=next((e for u,v,e in ports if v==outer_blue),None)
                if outer_stub is not None and colored[outer_stub]!=0:
                    for e in set(colored)-prior:colored[e]=3-colored[e]
    if outer_blue is not None:
        e=next(i for v,i in A[outer_blue] if tuple(sorted((outer_blue,v))) not in mixed)
        assert colored[e]==0
    assert len(colored)==len(G)
    allE=[[],[]];deg=[[0]*(2*n),[0]*(2*n)]
    for e,(u,v) in enumerate(G):
        for z in (0,1):
            c=colored[e]>>z&1;allE[c].append((u+n*z,v+n*z));deg[c][u+n*z]+=1;deg[c][v+n*z]+=1
    for v in range(n):
        c=int(deg[1][v]==1); assert deg[c][v]==deg[c][v+n]==1 and deg[1-c][v]==deg[1-c][v+n]==2
        allE[c].append((v,v+n));deg[c][v]+=1;deg[c][v+n]+=1
    assert all(d==2 for row in deg for d in row)
    if require_connected:assert conn(set(range(2*n)),allE[0]) and conn(set(range(2*n)),allE[1])
    return colored

def full(G):
    n,A=graph(G);E=[(u+n*z,v+n*z) for z in range(2) for u,v in G]+[(v,v+n) for v in range(n)];I=[sum(1<<e for e,(u,v) in enumerate(E) if x in (u,v)) for x in range(2*n)];F=(1<<len(E))-1;out=set();nodes=0;m=len(G)
    def rec(a,r):
        nonlocal nodes;nodes+=1
        while True:
            changed=False;best=0;score=100;want=-1
            for row in I:
                x=row&~a;k=x.bit_count();need=2-(row&r).bit_count()
                if not 0<=need<=k:return
                if not k:continue
                if need==0 or need==k:
                    a|=x
                    if need:r|=x
                    changed=True;continue
                s=6 if k==4 else 3 if k==3 else 2
                if s<score:best=x;score=s;want=need
            if not changed:break
        if not best:
            if conn(set(range(2*n)),[e for i,e in enumerate(E) if r>>i&1]) and conn(set(range(2*n)),[e for i,e in enumerate(E) if not r>>i&1]):out.add((r^(r>>m))&((1<<m)-1))
            return
        s=best
        while True:
            if s.bit_count()==want:rec(a|best,r|s)
            if not s:break
            s=(s-1)&best
    rec(1,1);return out,nodes

def cid(G,C):
    idx={tuple(sorted(e)):i for i,e in enumerate(G)};return sum(1<<idx[tuple(sorted((u,c[(i+1)%len(c)])))] for c in C for i,u in enumerate(c))

def planar(n):
    p=subprocess.run(['/tmp/plantri58','-d','-a',str(n//2+2)],capture_output=True,text=True,check=True)
    for line in p.stdout.splitlines():
        k,s=line.split();assert int(k)==n
        yield [(i,ord(v)-97) for i,row in enumerate(s.split(',')) for v in row if i<ord(v)-97]

if __name__=='__main__':
    t=time.monotonic();stats=Counter()
    for n in (4,6,8,10):
        for G in planar(n):
            F,raw=full(G);stats['raw_nodes']+=raw
            R=set()
            for C in families(G):
                stats['families']+=1;D=core(G,C)
                if D is None:stats['pseudoforest_excluded']+=1;continue
                if len(D[3])<2*(len(C)-1):stats['connector_excluded']+=1;continue
                W=solve_core(G,C,stats)
                if W:reconstruct(G,C,W);R.add(cid(G,C));stats['witnesses']+=1
            if n==4:R.add(0)
            assert R==F,(G,F-R,R-F)
            stats['graphs']+=1
        print('n',n,stats,'s',time.monotonic()-t,flush=True)
