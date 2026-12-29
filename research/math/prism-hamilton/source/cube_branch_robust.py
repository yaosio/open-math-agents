"""Robust cap-composition tests for cube atoms, reduced by cube symmetries.

Replay all two-child stabilizer orbits with:
  python prism-hamilton/source/cube_branch_robust.py
Optional arguments: child-count (default 2), orbit-index (default all).
For three or more children, test one representative by specifying its index.
The six permutations of cube coordinates fix retained cap 0.
"""
import itertools as it
from collections import defaultdict
from two_cap_robust import get_signatures, match, ports, glue
from three_cap_robust import opts, ts

cube = [(i,(i+1)%4) for i in range(4)] + [(i+4,(i+1)%4+4) for i in range(4)] + [(i,i+4) for i in range(4)]
# Cube adjacency is Hamming-distance one under this coordinate labeling.
bits = [0,1,3,2,4,5,7,6]
lab = {b:i for i,b in enumerate(bits)}


def orbit_reps(k):
    seen = set()
    out = []
    for xs in it.combinations(range(1,8),k):
        if xs in seen:
            continue
        orb = {tuple(sorted(lab[sum(((bits[x]>>j)&1)<<p[j] for j in range(3))] for x in xs))
               for p in it.permutations(range(3))}
        assert all(y not in seen for y in orb)
        seen |= orb
        out.append((xs,len(orb)))
    assert len(seen) == sum(1 for _ in it.combinations(range(1,8),k))
    return out


def check(xs):
    S,nodes,adj,E = get_signatures(cube,0,*xs)
    k = len(xs)
    print('cube children',xs, len(S),'signatures,',nodes,'nodes',flush=True)
    R = defaultdict(dict)
    for sig,mask in S.items():
        ro = sorted(ports(sig[0]) & set(range(6)))
        if len(ro)!=2 or not (ro[0]<3<=ro[1]) or ro[0]>=ro[1]-3:
            continue
        e = (ro[0],ro[1]-3)
        qs = list(match(sorted(set(range(6))-set(ro))))
        for chs in it.product(*(opts(sig,j) for j in range(1,k+1))):
            Q = [glue(sig[c],sum((x[2][c] for x in chs),())) for c in (0,1)]
            if None not in Q and Q[0]==(tuple(ro),):
                key = (qs.index(Q[1]),tuple((t,p) for t,p,_ in chs))
                R[e].setdefault(key,dict(mask=mask,parent=sig,children=[x[2] for x in chs],output=Q))
    # For each child, a 27-bit mask describes allowable missing-option vectors.
    # Multi-child response coverage is a union of Cartesian-product masks.
    choices = list(it.product(range(3),repeat=3))
    masks = {(t,p):sum(1<<j for j,m in enumerate(choices) if m[t]!=p)
             for t in range(3) for p in range(3)}
    total = 27**k
    full = (1<<total)-1
    def prodmask(tp):
        r = 1
        stride = 1
        for t,p in reversed(tp):
            r = sum(r << (j*stride) for j in range(27) if masks[t,p]>>j&1)
            stride *= 27
        return r
    rows = []
    overall = True
    for e in ts:
        cov = [0,0,0]
        for q,tp in R[e]:
            m = prodmask(tp)
            for q0 in range(3):
                if q!=q0:
                    cov[q0] |= m
        counts = [x.bit_count() for x in cov]
        passed = all(x==full for x in cov)
        overall &= passed
        print(' exit',e,'responses',len(R[e]),'coverage',counts,'of',total,'PASS',passed,flush=True)
        if not passed:
            q0 = next(i for i,x in enumerate(cov) if x!=full)
            missing = full ^ cov[q0]
            j = (missing & -missing).bit_length()-1
            ms=[]
            for _ in range(k):
                ms.append(choices[j%27]);j//=27
            print('   obstruction: omitted outer pair',q0,'child omissions',list(reversed(ms)),flush=True)
        rows.append(dict(outer_exit=e,counts=counts,passed=passed,
                         responses=[dict(q=q,tp=tp,**w) for (q,tp),w in R[e].items()]))
    return dict(children=list(xs),edges=cube,caps=[0,*xs],neighbors=adj,prism_fragment_edges=E,
                signatures=len(S),nodes=nodes,passed=overall,rows=rows)


if __name__=='__main__':
    import sys,json
    k=int(sys.argv[1]) if len(sys.argv)>1 else 2
    reps=orbit_reps(k)
    print('orbits', reps,flush=True)
    indices=[int(sys.argv[2])] if len(sys.argv)>2 else range(len(reps))
    if k>2 and len(sys.argv)<=2:
        raise SystemExit('choose one orbit index for >=3 children')
    rows=[check(reps[i][0]) for i in indices]
    if len(sys.argv)>3:
        with open(sys.argv[3],'w') as f:json.dump(rows,f,indent=2)
