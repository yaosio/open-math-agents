"""Diagnostic: require the particular near-dominating shape from Tutte-cycle reduction."""
from single_cycle_rank import solve
from pentagon_smoothing_core import smooth
from collections import Counter
import json,time,sys

def one(G,x,a,b,deadline,S):
    n=max(max(e) for e in G)+1;A=[[] for i in range(n)]
    for u,v in G:A[u].append(v);A[v].append(u)
    N=(1<<n)-1
    def rec(path,s):
        if time.monotonic()>deadline:return None
        u=path[-1]
        for v in A[u]:
            if not s>>v&1:
                y=rec(path+[v],s|1<<v)
                if y:return y
        if a not in A[u] or len(path)%2 or len(path)<n//2:return None
        off=N^(s^(1<<x));inside_edges=[(u,v) for u,v in G if off>>u&1 and off>>v&1]
        if len(inside_edges)>1 or any(x not in e for e in inside_edges):return None
        S['near_dom_cycles']+=1
        W=solve(G,tuple(path))
        if W:return tuple(path),W
        return None
    return rec([a,b],(1<<a)|(1<<b)|(1<<x))

if __name__=='__main__':
    p=sys.argv[1] if len(sys.argv)>1 else 'prism-hamilton/notes/pentagon-single-rank.json'
    rows=json.load(open(p));S=Counter();st=time.monotonic();out=[]
    for z in rows:
        G,Q=z['G'],z['Q'];n=len(G)*2//3;S['faces']+=1
        for j in range(5):
            X=smooth(G,Q,j)
            if X:
                W=one(*X,time.monotonic()+.15,S)
                if W:S['rank_near_dom']+=1;out.append(dict(G=G,Q=Q,j=j,witness=W));break
        else:S['unresolved']+=1;print('unresolved',n,Q,flush=True)
        if S['faces']%200==0:print(S,'sec',time.monotonic()-st,flush=True)
    print(S,'elapsed',time.monotonic()-st,flush=True)
    json.dump(out,open(p.replace('.json','-near-dom.json'),'w'))
