#!/usr/bin/env python3
"""Universal normalization of two full-degree pair links sharing a full-degree point.
A 70-word solution has >=8 degree-20 points, each has at most five pair-degree deficits.
Choose x with two distinct degree-20 neighbors y,z of pair-degree 5. Normalize x,y first.
If z is the common-link leftover, the x,z link's 5 triples partition the 5 old triples in a
3-regular bipartite 5x5 incidence graph. If z belongs to an old triple, four new triples cover
12 of 13 points outside that old block; row degree 3, group capacities 3,3,3,3,1.
Enumerate matrix isomorphism types exactly under row/old-group permutations.
"""
import itertools,collections,sys,json,time,os
os.environ.setdefault('OMP_NUM_THREADS','1');os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
from canonical_pair import COMMON,subsets,XY
X=1<<16;Y=1<<17

def matrices(nrows,ngroups,cap):
    # rows are size-three subsets of group columns, row order immaterial
    row=list(itertools.combinations(range(len(cap)),3));seen=set();out=[];perms=list(itertools.permutations(range(ngroups)))
    for rs in itertools.combinations_with_replacement(row,nrows):
        use=collections.Counter(i for s in rs for i in s)
        if any(use[i]>cap[i] for i in range(len(cap))):continue
        canon=min(tuple(sorted(tuple(sorted(p[i] if i<ngroups else i for i in s)) for s in rs)) for p in perms)
        if canon in seen:continue
        seen.add(canon);out.append(canon)
    return out

def materialize(rs,groups,z):
    use=[list(g) for g in groups];extra=[]
    for s in rs:extra.append(X|(1<<z)|sum(1<<use[i].pop() for i in s))
    fixed=COMMON+extra
    assert all((x&y).bit_count()<=2 for x,y in itertools.combinations(fixed,2))
    return z,fixed

def cases():
    for rs in matrices(5,5,[3]*5):yield 'leftover',rs,materialize(rs,[range(3*i,3*i+3) for i in range(5)],15)
    for rs in matrices(4,4,[3]*4+[1]):yield 'in-group',rs,materialize(rs,[range(3*i,3*i+3) for i in range(1,5)]+[[15]],0)

def build(z,fixed):
    import numpy as np
    from scipy.sparse import csc_matrix
    forbidden={t for b in fixed for t in subsets(b,3)};cand=[]
    for s in itertools.combinations(range(18),5):
        b=sum(1<<i for i in s)
        if b&XY==XY or b&(X|1<<z)==(X|1<<z) or any(t in forbidden for t in subsets(b,3)):continue
        cand.append(b)
    rr=[];cc=[];vv=[];lo=[];hi=[];nr=0
    for k,cap in [(3,1),(2,5),(1,20)]:
        ts=sorted({t for b in cand for t in subsets(b,k)});idx={t:nr+i for i,t in enumerate(ts)}
        limits=[cap-sum((t&b)==t for b in fixed) for t in ts];lo.extend([0.]*len(ts));hi.extend(limits);nr+=len(ts)
        for i,b in enumerate(cand):
            r=[idx[t] for t in subsets(b,k)];rr.extend(r);cc.extend([i]*len(r));vv.extend([1]*len(r))
    # Fix the three anchor degrees, and overall total. Pair degree x-y and x-z
    # already saturated by the fixed common link blocks.
    for bit in [16,17,z]:
        for i,b in enumerate(cand):
            if b>>bit&1:rr.append(nr);cc.append(i);vv.append(1)
        need=20-sum(b>>bit&1 for b in fixed);lo.append(need);hi.append(need);nr+=1
    rr.extend([nr]*len(cand));cc.extend(range(len(cand)));vv.extend([1]*len(cand));lo.append(70-len(fixed));hi.append(70-len(fixed));nr+=1
    A=csc_matrix((vv,(rr,cc)),shape=(nr,len(cand)));return cand,A,np.array(lo),np.array(hi)

def main():
    import numpy as np
    from scipy.optimize import milp, Bounds, LinearConstraint
    cs=list(cases());print('canonical cases',collections.Counter(t for t,_,_ in cs),flush=True)
    for i,(kind,rs,(z,fixed)) in enumerate(cs):
        c,A,lo,hi=build(z,fixed);print('case',i,kind,rs,'fixed',len(fixed),'candidates',len(c),flush=True)
        if len(sys.argv)<2 or sys.argv[1]=='list':continue
        import warnings
        t=time.monotonic()
        with warnings.catch_warnings():
            warnings.filterwarnings('ignore',message='Unrecognized options');r=milp(np.zeros(len(c)),integrality=np.ones(len(c)),bounds=Bounds(0,1),constraints=LinearConstraint(A,lo,hi),options={'time_limit':float(sys.argv[1]),'threads':1})
        out=[] if r.x is None else fixed+[b for b,x in zip(c,r.x) if x>.5];assert len(set(out))==len(out) and all((x&y).bit_count()<=2 for x,y in itertools.combinations(out,2));print('status',i,r.status,'words',len(out),'seconds',time.monotonic()-t,flush=True)
        if len(out)>=70:open('canonical-star-candidate.txt','w').write(''.join(format(b,'018b')+'\n' for b in out));break
if __name__=='__main__':main()
