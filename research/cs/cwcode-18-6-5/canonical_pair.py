#!/usr/bin/env python3
"""Universal reduction for a 70-word code: at least 8 points have degree 20.
For each degree-20 point, sum of pair deficits from 5 is 5. At most five other
points have pair-degree <5. Therefore two full-degree points have pair-degree 5.
Fix those to bits 16,17; their five shared blocks partition 15 further bits into
five triples with one point left over. All valid 70 codes can be relabeled this way.
"""
import os
os.environ.setdefault('OMP_NUM_THREADS','1');os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
import itertools,json,time,warnings,sys
N=18;XY=(1<<16)|(1<<17)
COMMON=[XY|sum(1<<i for i in range(3*j,3*j+3)) for j in range(5)]
def subsets(b,k):return [sum(1<<i for i in s) for s in itertools.combinations([i for i in range(N) if b>>i&1],k)]
def build():
    import numpy as np
    from scipy.sparse import csc_matrix
    fixed=set(t for b in COMMON for t in subsets(b,3));cand=[]
    for s in itertools.combinations(range(N),5):
        b=sum(1<<i for i in s)
        if b&XY==XY or any(t in fixed for t in subsets(b,3)):continue
        cand.append(b)
    rr=[];cc=[];vv=[];caps=[];nr=0
    for k,cap in [(3,1),(2,5),(1,20)]:
        ts=sorted({t for b in cand for t in subsets(b,k)});idx={t:nr+i for i,t in enumerate(ts)}
        caps.extend(cap-sum((t&b)==t for b in COMMON) for t in ts);nr+=len(ts)
        for i,b in enumerate(cand):
            r=[idx[t] for t in subsets(b,k)];rr.extend(r);cc.extend([i]*len(r));vv.extend([1]*len(r))
    lo=[0.]*nr;hi=list(caps)
    for m,target in [(1<<16,15),(1<<17,15),(0,35)]:
        for i,b in enumerate(cand):
            if b&XY==m:rr.append(nr);cc.append(i);vv.append(1)
        nr+=1;lo.append(target);hi.append(target)
    A=csc_matrix((vv,(rr,cc)),shape=(nr,len(cand)))
    return cand,A,np.array(lo),np.array(hi)
def main():
    import numpy as np
    from scipy.optimize import milp, Bounds, LinearConstraint
    t=time.monotonic();c,A,lo,hi=build();print('candidates',len(c),'by type', {m:sum(b&XY==m for b in c) for m in (0,1<<16,1<<17)},'constraints',A.shape[0],flush=True)
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore',message='Unrecognized options');r=milp(np.zeros(len(c)),integrality=np.ones(len(c)),bounds=Bounds(0,1),constraints=LinearConstraint(A,lo,hi),options={'time_limit':float(sys.argv[1])if len(sys.argv)>1 else 60,'threads':1})
    out=[] if r.x is None else COMMON+[b for b,x in zip(c,r.x) if x>.5];assert len(set(out))==len(out) and all((x&y).bit_count()<=2 for x,y in itertools.combinations(out,2));print('status',r.status,'words',len(out),'seconds',time.monotonic()-t,flush=True)
    if len(out)>=70:open('canonical-pair-candidate.txt','w').write(''.join(format(b,'018b')+'\n' for b in out))
if __name__=='__main__':main()
