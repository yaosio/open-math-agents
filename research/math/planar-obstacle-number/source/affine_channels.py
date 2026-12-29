"""Exact rational skeleton proof-of-construction for finite T x K_w subgraphs.
No finite experiment is used as evidence for the universal theorem.
All output blockers are polygonal trees; the proof explains robust thickening.
"""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import combinations, product
import random, argparse, time

def add(a,b): return tuple(x+y for x,y in zip(a,b))
def sub(a,b): return tuple(x-y for x,y in zip(a,b))
def mul(a,t): return tuple(x*t for x in a)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def cross(a,b): return a[0]*b[1]-a[1]*b[0]
def rot(a): return -a[1],a[0]
def orient(a,b,c): return cross(sub(b,a),sub(c,a))
def between(a,b,c): return all(min(x,y)<=z<=max(x,y) for x,y,z in zip(a,b,c))
def meets(a,b,c,d):
    o,p,q,r=orient(a,b,c),orient(a,b,d),orient(c,d,a),orient(c,d,b)
    if not o and between(a,b,c):return True
    if not p and between(a,b,d):return True
    if not q and between(c,d,a):return True
    if not r and between(c,d,b):return True
    return o*p<0 and q*r<0

def bases(m):
    # Generic finite selection, reject midpoints on another base chord.
    rng=random.Random(1151)
    while True:
        ts=rng.sample(range(-300,301),m)
        vs=[(Q(10000-t*t,10000+t*t),Q(200*t,10000+t*t)) for t in ts]
        pairs=list(combinations(vs,2))
        if any(add(a,b)==(0,0) for a,b in pairs):continue
        if any(orient(c,d,mid)==0 and between(c,d,mid)
               for i,(a,b) in enumerate(pairs) for mid in [mul(add(a,b),Q(1,2))]
               for j,(c,d) in enumerate(pairs) if i!=j):continue
        return vs

def make_tree(depth,width,seed):
    rng=random.Random(seed)
    # 1,2 labels for children; arbitrary subset of allowed template edges.
    nodes=[(0,0,None)]
    for h in range(1,depth+1):
        for p in [i for i,(lev,_,_) in enumerate(nodes) if lev==h-1]:
            for digit in (1,2):nodes.append((h,digit,p))
    vs=list(product(range(len(nodes)),range(width)))
    es=set()
    for a,b in combinations(vs,2):
        if a[0]==b[0] or nodes[a[0]][2]==b[0] or nodes[b[0]][2]==a[0]:
            if rng.randrange(4)!=0:es.add(frozenset((a,b)))
    return nodes,vs,es

def construct(nodes,vertices,edges,q,eps,base,compact=False):
    # Base is keyed by labels; same-label combs and cross-label channels.
    labels={v:(nodes[v[0]][0]%3,0 if compact else nodes[v[0]][1],v[1]) for v in vertices}
    codes=[]
    for _,digit,p in nodes:codes.append(Q(1) if p is None else q*codes[p]+digit)
    t={v:eps*codes[v[0]] for v in vertices}
    if len(set(codes))!=len(codes):raise ValueError("code collision")
    pos={v:add(base[labels[v]],mul(rot(base[labels[v]]),t[v])) for v in vertices}
    groups=defaultdict(list)
    for v in vertices:groups[labels[v]].append(v)
    obstacles=[]
    for l,vs in groups.items():
        vs=sorted(vs,key=t.get)
        if len(vs)<2:continue
        v=base[l];tang=rot(v)
        gaps=[(t[a]+t[b])/2 for a,b in zip(vs,vs[1:])]
        ends=[add(v,mul(tang,x)) for x in gaps]
        tops=[add(x,mul(v,eps)) for x in ends]
        obstacles.append(list(zip(tops,ends))+[(tops[0],tops[-1])])
    for la,lb in combinations(groups,2):
        # order so (M,D) is positively oriented; ratio s/c rational.
        a,b=base[la],base[lb]
        if cross(a,b)<0:a,b,la,lb=b,a,lb,la
        mid=mul(add(a,b),Q(1,2)); diff=mul(sub(b,a),Q(1,2))
        r=cross(a,b)/(1+dot(a,b))
        assert r>0
        def world(x,y):return add(mul(mid,x),mul(diff,y))
        pairs=list(product(groups[la],groups[lb]))
        if la[0]==lb[0]: qq,trans=Q(1),[Q(0)]
        elif (lb[0]-la[0])%3==1 and (compact or lb[1]>0):
            qq=q;trans=[eps*j for j in (range(1,3) if compact else [lb[1]])]
        elif (la[0]-lb[0])%3==1 and (compact or la[1]>0):
            qq=1/q;trans=[-eps*j/q for j in (range(1,3) if compact else [la[1]])]
        else:qq,trans=None,[]
        def xy(p,Y):
            x,y=map(t.get,p)
            if abs(Y)>=1-max(abs(x/r),abs(y/r)):raise ValueError("height beyond endpoints")
            return 1+(r*r*(x-y-Y*(x+y))+2*r*x*y)/(2*r+y-x)
        families={ee:[p for p in pairs if t[p[1]]==qq*t[p[0]]+ee] for ee in trans}
        families={ee:g for ee,g in families.items() if g}
        good=[p for g in families.values() for p in g]
        if any(frozenset(p) in edges and p not in good for p in pairs):raise RuntimeError("template edge outside affine relation")
        if not good:
            xx=[xy(p,Q(0)) for p in pairs]
            obstacles.append([(world(min(xx)-eps*eps,0),world(max(xx)+eps*eps,0))])
            continue
        # F and M in scaled coordinates, evaluate exact derivative ratio.
        def contact(p,ee):
            x=t[p[0]];den=2*r+(qq-1)*x+ee;dd=qq-1
            nf=r*r*((1-qq)*x-ee)+2*r*x*(qq*x+ee)
            df=r*r*(1-qq)+2*r*(2*qq*x+ee)
            nm=r*r*((1+qq)*x+ee);dm=r*r*(1+qq)
            return (df*den-nf*dd)/(dm*den-nm*dd)
        ys={p:contact(p,ee) for ee,g in families.items() for p in g}
        if len(set(ys.values()))!=len(ys) and len(families)==1:raise ValueError("contact collision")
        Y0=(1-qq)/(1+qq)
        Yb=min(Y0,min(ys.values()))-eps
        channels=sorted((min(xy(p,Yb) for p in g), max(xy(p,Yb) for p in g), ee)
                        for ee,g in families.items())
        if any(channels[i][1]>=channels[i+1][0] for i in range(len(channels)-1)):raise ValueError("channel overlap")
        bad=[xy(p,Yb) for p in pairs if p not in good]
        if any(L<=x<=R for x in bad for L,R,_ in channels):raise ValueError("channel overlap")
        bins=defaultdict(list)
        boundaries=[z for L,R,_ in channels for z in (L,R)]
        for x in bad:bins[sum(R<x for L,R,_ in channels)].append(x)
        for side in bins.values():
            pad=min(abs(z-b) for z in side for b in boundaries)/4
            obstacles.append([(world(min(side)-pad,Yb),world(max(side)+pad,Yb))])
        for ee,g in families.items():
            missing=[p for p in g if frozenset(p) not in edges]
            if not missing:continue
            lo,hi=min(ys[p] for p in missing),max(ys[p] for p in missing)
            spine=min(xy(p,y) for p in g for y in (lo,hi))-eps*eps
            teeth=[]
            for p in missing:
                Y=ys[p];X=xy(p,Y)
                if any(xy(b,Y)<=X for b in g if b!=p):raise ValueError("not exposed")
                teeth.append((world(spine,Y),world(X,Y)))
            obstacles.append(teeth+[(world(spine,lo),world(spine,hi))])
    return pos,obstacles

def verify(pos,obs,edges):
    # Skeletons are pairwise disjoint and avoid all vertices.
    # Exact test all pairs; required intersections become interior upon thickening.
    segs=[]
    for i,o in enumerate(obs):
        for x,y in o:
            if any(meets(x,y,p,p) for p in pos.values()):return False,"vertex contact"
            segs.append((i,x,y))
    # AABB speedup before rational orientation.
    def bbox(a,b,c,d):
        return all(max(min(x,y),min(z,w))<=min(max(x,y),max(z,w)) for x,y,z,w in zip(a,b,c,d))
    for (i,a,b),(j,c,d) in combinations(segs,2):
        if i!=j and bbox(a,b,c,d) and meets(a,b,c,d):return False,"blockers meet"
    for u,v in combinations(pos,2):
        a,b=pos[u],pos[v]
        blocked=any(bbox(a,b,c,d) and meets(a,b,c,d) for _,c,d in segs)
        if blocked==(frozenset((u,v)) in edges):return False,"incorrect visibility"
    return True, len(segs)

def main():
    p=argparse.ArgumentParser();p.add_argument("--depth",type=int,default=2);p.add_argument("--width",type=int,default=2);p.add_argument("--seed",type=int,default=1);p.add_argument("--compact",action="store_true");a=p.parse_args()
    nodes,vs,es=make_tree(a.depth,a.width,a.seed)
    ls=sorted({(nodes[v[0]][0]%3,0 if a.compact else nodes[v[0]][1],v[1]) for v in vs})
    base=dict(zip(ls,bases(len(ls))))
    q=Q(1000001,1000000)
    start=time.monotonic()
    for k in range(3,50):
        eps=Q(1,10**k)
        try:pos,obs=construct(nodes,vs,es,q,eps,base,a.compact)
        except ValueError:continue
        ok,detail=verify(pos,obs,es)
        if ok:
            print(f"PASS vertices={len(vs)} edges={len(es)} labels={len(ls)} obstacles={len(obs)} skeleton_segments={detail} epsilon=1e-{k} q={q} seconds={time.monotonic()-start:.3f}")
            return
    raise SystemExit("FAIL: no certified skeleton found in diagnostic parameter ladder")
if __name__=="__main__":main()
