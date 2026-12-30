"""Finite-window refinement of merged strip automata.
Each history of at most L ranks must admit ONE fixed rational-slope chamber
and intercept across the entire window, checked by exact rational open
interval intersection. Combining windows is still an overapproximation.
"""
from fractions import Fraction as F
from itertools import combinations,product
from rank_merge_automata import build_merge
import argparse,json,time

def build(W,L):
    base=build_merge(W);ids={t:i for i,t in enumerate(base['status'])}
    S=list(product(range(W),repeat=2))
    events={(2*y+side,-2*x+side) for x,y in S for side in (-1,1)}
    cuts={F(0),F(1)}
    for a,b in combinations(events,2):
        if a[1]!=b[1]:
            s=F(b[0]-a[0],a[1]-b[1])
            if 0<s<1:cuts.add(s)
    cuts=sorted(cuts)
    G={};P={};EP={};pid=0
    def add(path,prof):
        G.setdefault(path,set());P[path]=P.get(path,0)|prof
    for lo,hi in zip(cuts,cuts[1:]):
        s=(lo+hi)/2;val=lambda e:(e[0]+e[1]*s)/2
        ev=sorted(events,key=val,reverse=True);E=[None]+ev+[None]
        wins=list(zip(E[1:],E[:-1]))
        statuses=[]
        for a,b in wins:
            t=((val(a)+val(b))/2 if a is not None and b is not None
                else val(a)+1 if a is not None else val(b)-1)
            h=(1+s)/2
            statuses.append(tuple(0 if y-s*x-t<=-h else 2 if y-s*x-t>=h else 1 for x,y in S))
        orig=[ids[a] for a in statuses]
        trans=[ids[tuple(a[W*y+x] for x,y in S)] for a in statuses]
        def shift(e,r):return None if e is None else (e[0]+2*r,e[1]-2*r)
        def intersect(lb,ub,lows,highs):
            for a in lows:
                if a is None:continue
                for b in highs:
                    if b is None:continue
                    c,d=a[0]-b[0],a[1]-b[1]
                    if not d:
                        if c>=0:return None
                    elif d>0:ub=min(ub,F(-c,d))
                    else:lb=max(lb,F(-c,d))
            return (lb,ub) if lb<ub else None
        adj=[[] for _ in wins]
        for i,(a,b) in enumerate(wins):
            for j in range(i,len(wins)):
                c,d=wins[j]
                if intersect(lo,hi,[a,shift(c,1)],[b,shift(d,1)]):adj[i].append(j)
        # DFS feasible paths up to L; every edge between histories of length
        # L-1 comes from an actual L-window; all shorter prefixes included.
        def dfs(path,lb,ub,lows,highs):
            t=len(path)
            if t<=L-1:
                add(tuple(orig[i] for i in path),1<<pid)
                add(tuple(trans[i] for i in path),1<<(pid+1))
            if t>=2:
                for mp,pr in [(orig,1<<pid),(trans,1<<(pid+1))]:
                    a=tuple(mp[i] for i in path[:-1])
                    b=tuple(mp[i] for i in (path[1:] if t==L else path))
                    add(a,pr);add(b,pr);G[a].add(b);EP[a,b]=EP.get((a,b),0)|pr
            if t==L:return
            for j in adj[path[-1]]:
                a,b=wins[j];a=shift(a,t);b=shift(b,t)
                h=intersect(lb,ub,[a],highs+[b])
                if h is None:continue
                h=intersect(*h,lows,[b])
                if h is None:continue
                dfs(path+[j],*h,lows+[a],highs+[b])
        for i,(a,b) in enumerate(wins):dfs([i],lo,hi,[a],[b])
        pid+=2
    states=sorted(G,key=lambda a:(len(a),a));M={a:i for i,a in enumerate(states)}
    start=[M[(i,)] for i in range(len(base['masks']))]
    return base,{'current':[a[-1] for a in states],'profile':[P[a] for a in states],
        'next':[tuple(sorted(M[b] for b in G[a])) for a in states],
        'edge_profile':[[EP[a,states[j]] for j in sorted(M[b] for b in G[a])] for a in states],
        'start':start,'L':L}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('L',type=int);ap.add_argument('--out');a=ap.parse_args()
    st=time.monotonic();base,h=build(6,a.L)
    print('L',a.L,'base states',len(base['masks']),'history states',len(h['current']),'edges',sum(map(len,h['next'])),'seconds',round(time.monotonic()-st,3))
    if a.out:json.dump({'base':base,'history':h},open(a.out,'w'))
