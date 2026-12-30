"""Merge local strip automata by complete 3-status vector, arbitrary width.
Unioning transitions permits changes of slope chamber and shallow/steep
type between ranks, a SAFE OVERAPPROXIMATION. Status vectors are componentwise
nondecreasing so strict transitions form a DAG even after merging.
"""
from fractions import Fraction as F
from itertools import combinations,product

def build_merge(W=5):
    S=list(product(range(W),repeat=2))
    events={(2*y+side,-2*x+side) for x,y in S for side in (-1,1)}
    def val(e,s):return (e[0]+e[1]*s)/2
    cuts={F(0),F(1)}
    for a,b in combinations(events,2):
        if a[1]!=b[1]:
            s=F(b[0]-a[0],a[1]-b[1])
            if 0<s<1:cuts.add(s)
    cuts=sorted(cuts)
    graph={};profile={};edge_profiles={};pid=0
    for L,H in zip(cuts,cuts[1:]):
        s=(L+H)/2;ev=sorted(events,key=lambda e:val(e,s),reverse=True)
        ends=[None]+ev+[None];wins=list(zip(ends[1:],ends[:-1]))
        sts=[]
        for lo,hi in wins:
            b=((val(lo,s)+val(hi,s))/2 if lo is not None and hi is not None
                else val(lo,s)+1 if lo is not None else val(hi,s)-1)
            w=(1+s)/2
            sts.append(tuple(0 if y-s*x-b<=-w else 2 if y-s*x-b>=w else 1 for x,y in S))
        def trans(t):return tuple(t[W*y+x] for x,y in S)
        def possible(lo,hi,lo2,hi2):
            def shift(e):return None if e is None else (e[0]+2,e[1]-2)
            lb,ub=L,H
            for l in (lo,shift(lo2)):
                if l is None:continue
                for u in (hi,shift(hi2)):
                    if u is None:continue
                    a,b=l[0]-u[0],l[1]-u[1]
                    if not b:
                        if a>=0:return False
                    elif b>0:ub=min(ub,F(-a,b))
                    else:lb=max(lb,F(-a,b))
            return lb<ub
        for i,(lo,hi) in enumerate(wins):
            graph.setdefault(sts[i],set());graph.setdefault(trans(sts[i]),set())
            profile[sts[i]]=profile.get(sts[i],0)|(1<<pid)
            profile[trans(sts[i])]=profile.get(trans(sts[i]),0)|(1<<(pid+1))
            for j in range(i,len(wins)):
                if possible(lo,hi,*wins[j]):
                    a,b=sts[i],sts[j]
                    assert all(x<=y for x,y in zip(a,b))
                    graph[a].add(b);graph[trans(a)].add(trans(b))
                    edge_profiles[a,b]=edge_profiles.get((a,b),0)|(1<<pid)
                    at,bt=trans(a),trans(b)
                    edge_profiles[at,bt]=edge_profiles.get((at,bt),0)|(1<<(pid+1))
        pid+=2
    states=sorted(graph,key=lambda s:(sum(s),s));ids={s:i for i,s in enumerate(states)}
    masks=[sum(1<<i for i,a in enumerate(s) if a==1) for s in states]
    adj=[tuple(sorted(ids[b] for b in graph[a])) for a in states]
    assert all(j>=i for i,ar in enumerate(adj) for j in ar)
    return {'status':states,'masks':masks,'next':adj,'W':W,'profile':[profile[a] for a in states],
            'edge_profile':[[edge_profiles[a,states[j]] for j in ar] for a,ar in zip(states,adj)]}
if __name__=='__main__':
    for W in (4,5,6,7):
        p=build_merge(W)
        print(W,'states',len(p['masks']),'edges',sum(map(len,p['next'])),'self',sum(i in a for i,a in enumerate(p['next'])))
