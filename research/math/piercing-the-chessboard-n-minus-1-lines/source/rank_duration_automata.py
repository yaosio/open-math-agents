"""Finite capped-duration trajectories for globally straight generic strips.
For shallow slope 0<s<1, K=s/(1-s), T=b/(1-s). Rank events are
e=T+a*K+b with integral a in [-W,W] and half-integral b of span W.
Only fractional T matters for the differences of event ceils. Enumerate
all (K, frac(T)) open arrangement cells up to Kmax=C+W+2.
Above Kmax gaps of distinct a events exceed C; equal-a gaps are fixed
integers. Durations >=C can repeat arbitrarily; this is an overapprox,
but every actual trajectory is in it. Generic perturbation preserves
all already pierced cells and avoids all relevant thresholds.
"""
from fractions import Fraction as F
from itertools import product
from rank_merge_automata import build_merge
import argparse,json,time

def ceil(q):return -(-q.numerator//q.denominator)
def build(W=6,C=8):
    base=build_merge(W);S=list(product(range(W),repeat=2));ids={t:i for i,t in enumerate(base['status'])}
    n=len(S);Kmax=C+W+2
    # K where fractional thresholds cross: (m-n)/(a-a') or
    # (m-1/2)/a at f=0 or1. All are rational denom <=2W.
    cuts=sorted({F(0),F(Kmax)}|{F(i,d) for d in range(1,2*W+1) for i in range(1,Kmax*d)})
    profiles=set()
    def sample(K,f):
        # full rank event schedule after removing integer part T
        events={}
        for i,(x,y) in enumerate(S):
            l=ceil(f+K*(x-y-1)-y-F(1,2))
            h=ceil(f+K*(x-y+1)-y+F(1,2))
            assert l<=h
            events.setdefault(l,[]).append((i,1))
            events.setdefault(h,[]).append((i,2))
        ranks=sorted(events);st=[0]*n;runs=[(ids[tuple(st)],-1)]
        for z,r in enumerate(ranks):
            for i,a in sorted(events[r]):st[i]=a
            length=-1 if z==len(ranks)-1 else min(C,ranks[z+1]-r)
            runs.append((ids[tuple(st)],length))
        assert all(a!=0 for i,a in runs)
        profiles.add(tuple(runs))
        rt=[]
        for i,d in runs:
            v=base['status'][i];rt.append((ids[tuple(v[W*y+x] for x,y in S)],d))
        profiles.add(tuple(rt))
    for lo,hi in zip(cuts,cuts[1:]):
        K=(lo+hi)/2
        fs=sorted({F(0),F(1)}|{ceil(K*a+F(1,2))-(K*a+F(1,2)) for a in range(-W,W+1)})
        for f,g in zip(fs,fs[1:]):
            if f<g:sample(K,(f+g)/2)
    K=F(Kmax)+F(1,2*W+1)
    fs=sorted({F(0),F(1)}|{ceil(K*a+F(1,2))-(K*a+F(1,2)) for a in range(-W,W+1)})
    for f,g in zip(fs,fs[1:]):
        if f<g:sample(K,(f+g)/2)
    # Build suffix-minimized nondeterministic duration automaton.
    # Node signature (status, loop, next node); loops only when
    # actual dwell may be >=C or is an initial/final unbounded run.
    nodes=[];index={}
    def node(label,loop,succ):
        signature=(label,loop,succ)
        if signature not in index:index[signature]=len(nodes);nodes.append(signature)
        return index[signature]
    for p in sorted(profiles):
        succ=-1
        for label,d in reversed(p):
            if d==-1:succ=node(label,True,succ)
            elif d==C:
                succ=node(label,True,succ)
                for _ in range(C-1):succ=node(label,False,succ)
            else:
                for _ in range(d):succ=node(label,False,succ)
    starts=[[] for _ in base['masks']];edges=[]
    for i,(a,loop,succ) in enumerate(nodes):
        es=([i] if loop else [])+([succ] if succ>=0 else [])
        assert all(nodes[j][0] in base['next'][a] for j in es),(i,a,es)
        edges.append(es);starts[a].append(i)
    return base,{'status':[x[0] for x in nodes],'next':edges,'start':starts,'profiles':len(profiles),'C':C,'Kmax':Kmax,'K_cells':len(cuts)-1}

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('C',type=int);ap.add_argument('--out');a=ap.parse_args()
    st=time.monotonic();base,h=build(6,a.C)
    print('C',a.C,'base',len(base['masks']),'duration profiles',h['profiles'],'nodes',len(h['status']),'edges',sum(map(len,h['next'])),'K cells',h['K_cells'],'seconds',round(time.monotonic()-st,3))
    if a.out:json.dump({'base':base,'duration':h},open(a.out,'w'))
