"""Targeted diagnostic: lift a basic pentagon when smoothed cap outside S and paired edge mixed."""
from mixed_core import graph,core,reconstruct,even_cycles,solve_core
from signed_connector_packing import exact
from collections import Counter
from itertools import combinations
import subprocess,time,sys

def pentagons(G):
    n,A=graph(G)
    for start in range(n):
        def rec(path):
            if len(path)==5:
                if path[0] in [u for u,_ in A[path[-1]]] and path[1]<path[-1]:yield path
                return
            for v,_ in A[path[-1]]:
                if v>start and v not in path:yield from rec(path+[v])
        yield from rec([start])

def smooth(G,Q,j):
    n,A=graph(G);Q=Q[j:]+Q[:j];S=set(Q);P=[next(v for v,_ in A[u] if v not in S) for u in Q]
    if len(set(P))!=5:return None
    R=sorted(set(range(n))-S);mp={v:i for i,v in enumerate(R)};x=len(R);a,b=mp[P[0]],mp[P[1]];F=[(mp[u],mp[v]) for u,v in G if u not in S and v not in S]
    if any({u,v}=={a,b} for u,v in F):return None
    F.extend([(a,b)]+[(x,mp[v]) for v in P[2:]])
    nn,AA=graph(F)
    # For inductive use require smaller simple 3-vertex-connected graph.
    for u,v in combinations(range(nn),2):
        root=next(w for w in range(nn) if w not in (u,v));seen={root};todo=[root]
        for w in todo:
            for z,_ in AA[w]:
                if z not in (u,v) and z not in seen:seen.add(z);todo.append(z)
        if len(seen)!=nn-2:return None
    return F,x,a,b

def target(G,x,a,b,stats):
    n,_=graph(G);C=[(m,c) for m,c in even_cycles(G,n//2+4) if not m>>x&1]
    tagged=[(m,c) for m,c in C if any({u,c[(i+1)%len(c)]}=={a,b} for i,u in enumerate(c))]
    for d in range((n//2)%2,min(5,n//2+1),2):
        t=n//2-2+d
        for m,c in tagged:
            if len(c)-2>t:continue
            def rec(at,used,left,cs):
                if left==0:
                    D=core(G,cs);stats['families']+=1
                    if D is None:return None
                    W=exact(cs,D[3]) if d<=1 else solve_core(G,cs)
                    if W:reconstruct(G,cs,W);return cs,W
                    return None
                for j in range(at,len(C)):
                    bits,z=C[j];l=len(z)-2
                    if l<=left and not bits&used:
                        w=rec(j+1,used|bits,left-l,cs+[z])
                        if w:return w
                return None
            W=rec(0,m,t-(len(c)-2),[c])
            if W:return W
    return None
if __name__=='__main__':
    S=Counter();st=time.monotonic()
    for n in map(int,sys.argv[1:] or [20,24,26,28]):
        p=subprocess.Popen(['/tmp/plantri58','-d','-a','-m5',str(n//2+2)],stdout=subprocess.PIPE,stderr=subprocess.DEVNULL)
        for line in p.stdout:
            _,s=line.rstrip(b'\r\n').split(b' ',1);G=[(i,v-97) for i,row in enumerate(s.split(b',')) for v in row if i<v-97];S['graphs']+=1
            for Q in pentagons(G):
                S['faces']+=1
                for j in range(5):
                    T=smooth(G,Q,j)
                    if T is None:continue
                    stats=Counter();W=target(*T,stats);S['families']+=stats['families']
                    if W:break
                else:S['unresolved']+=1;print('failed bounded',n,Q,flush=True)
        p.wait();print(n,S,'sec',time.monotonic()-st,flush=True)
