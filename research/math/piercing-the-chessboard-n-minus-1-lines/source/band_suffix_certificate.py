"""Extract a terminal band-coloring obstruction from a survivor path.
Each learned mask-pattern has explicit reference chain and finite CSP
certificate; it is an all-length suffix obstruction, not a board-specific
blind cut.
"""
import re,sys,itertools,json,time
from rank_merge_automata import build_merge
from integer_transversal import solve,verify
W=6;s=W-1;S=list(itertools.product(range(W),repeat=2));AL=(1<<(W*W))-1
def parse(path):
    P=build_merge(W);masks=P['masks']
    seq=[]
    for line in open(path):
        if re.match(r'^\d+ \d+ \d+ \d+$',line):
            a,b,c,R=map(int,line.split());seq.append((AL^(masks[a]|masks[b]|masks[c]),R))
    assert seq
    return seq
def choose_reference(seq):
    X=[];x=y=0
    for r,(U,R) in enumerate(seq):
        # bitwise intersection of U,R and candidate bit; ensure no precedence ambiguity.
        q=next(((a,b) for i,(a,b) in enumerate(S) if a>=x and b>=y and (U&R)&(1<<i)),None)
        if q is None:return None
        x,y=q;X.append((r+x,r+y))
    return X
def all_band(seq):
    p=len(seq);out=set()
    for r,(U,R) in enumerate(seq):
        for i,(a,b) in enumerate(S):
            if U>>i&1 and (r==p-1 or a==0 or b==0):out.add((r+a,r+b))
    return out
def comparable(p,q):return (p[0]-q[0])*(p[1]-q[1])>0
def csp(anchors,points,maxnodes=200000):
    """Return SAT/UNSAT/UNKNOWN via exact anchored color assignment."""
    points=tuple(sorted(set(points)-set(anchors)))
    G=[[a] for a in anchors]
    domains={p:tuple(i for i,a in enumerate(anchors) if not comparable(p,a)) for p in points}
    nodes=0
    from functools import lru_cache
    @lru_cache(None)
    def feasible(C):return not any(comparable(a,b) for a,b in itertools.combinations(C,2)) and verify(C,solve(C))
    def dfs(rem):
        nonlocal nodes
        nodes+=1
        if nodes>maxnodes:return None
        if not rem:return True
        choices=[]
        for p in rem:
            valid=[j for j in domains[p] if feasible(tuple(sorted(G[j]+[p])))]
            if not valid:return False
            choices.append((len(valid),p,valid))
        _,p,valid=min(choices)
        rr=tuple(q for q in rem if q!=p)
        unknown=False
        for j in valid:
            G[j].append(p);res=dfs(rr);G[j].pop()
            if res is True:return True
            if res is None:unknown=True
        return None if unknown else False
    return dfs(points),nodes
def extract(seq):
    ref=choose_reference(seq)
    if ref is None:return None
    B=all_band(seq);p=len(seq)
    points=B-set(ref)
    print('band',len(B),'p',p,flush=True)
    for window in range(1,p+1):
        t=p-window
        Q={q for q in points if min(q)>=t}
        r0=max(0,t-s)
        if not Q:continue
        ok,nodes=csp(ref[r0:],Q,maxnodes=5000)
        if ok is False:
            print('suffix',window,'CSP UNSAT nodes',nodes,flush=True)
            break
    else:return None
    # Minimize points, then trim unnecessary prefix anchors when all prior
    # ranks are geometrically strictly below the core (regardless offsets).
    for q in sorted(Q):
        v,_=csp(ref[r0:],Q-{q},maxnodes=10000)
        if v is False:Q.remove(q)
    r0=max(0,min(min(q) for q in Q)-s)
    assert csp(ref[r0:],Q)[0] is False
    req=[0]*(p-r0)
    for r in range(r0,p):
        x,y=ref[r];a,b=x-r,y-r
        req[r-r0]|=1<<(W*a+b)
    # canonical ranks of core points, terminal block includes all offsets.
    for x,y in Q:
        r=min(x,y,p-1);a,b=x-r,y-r
        assert r>=r0
        req[r-r0]|=1<<(W*a+b)
    assert all(U&R==R for (U,_),R in zip(seq[r0:],req))
    start_anchor=(ref[r0][0]-r0)*W+ref[r0][1]-r0
    out={'length':p-r0,'start_only':r0==0 and min(min(q) for q in Q)<s,
        'first_anchor':start_anchor,'required_masks':req,
        'ref':[(x-r0,y-r0) for x,y in ref[r0:]],
        'core':[(x-r0,y-r0) for x,y in sorted(Q)]}
    print('pattern',json.dumps(out),flush=True)
    return out
def verify_pattern(o):
    r=list(map(tuple,o['ref']));P=list(map(tuple,o['core']));L=o['length']
    assert len(r)==len(o['required_masks'])==L
    for i,(x,y) in enumerate(r):
        assert 0<=x-i<W and 0<=y-i<W
        assert o['required_masks'][i]>>(W*(x-i)+y-i)&1
        if i:assert r[i-1][0]<x and r[i-1][1]<y
    assert o['first_anchor']==W*r[0][0]+r[0][1]
    for x,y in P:
        k=min(x,y,L-1)
        assert 0<=k<L and 0<=x-k<W and 0<=y-k<W
        assert o['required_masks'][k]>>(W*(x-k)+y-k)&1
        assert o['start_only'] or min(x,y)>=s
    assert csp(r,P)[0] is False
    return True
if __name__=='__main__':
    out=extract(parse(sys.argv[1]))
    if out:
        assert verify_pattern(out)
        if len(sys.argv)>2:
            try:P=json.load(open(sys.argv[2]))
            except FileNotFoundError:P=[]
            if out not in P:P.append(out)
            json.dump(P,open(sys.argv[2],'w'))
