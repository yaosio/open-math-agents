#!/usr/bin/env python3
"""Every 70-word packing has a point of degree 20 (since 5*70 > 18*19).
Its incident blocks delete the point to form a maximum (17,6,4) link.
Fix a known link, search ALL compatible nonincident words with exact sparse set packing.
"""
import os
os.environ.setdefault('OMP_NUM_THREADS','1');os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
from itertools import combinations
import numpy as np,time,sys,json,warnings
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix
N=18

def getsub(b,k):return [sum(1<<i for i in t) for t in combinations([i for i in range(N) if b>>i&1],k)]

def fit(base,pts,tlim):
    link=[b for b in base if any(b>>pt&1 for pt in pts)];target=70-len(link)
    fixed=set(t for b in link for t in getsub(b,3));cand=[]
    for c in combinations([i for i in range(N) if i not in pts],5):
        b=sum(1<<i for i in c)
        if all(t not in fixed for t in getsub(b,3)):cand.append(b)
    rr=[];cc=[];vv=[];caps=[];nr=0
    for k,cap in [(3,1),(2,5),(1,20)]:
        ts=sorted({t for b in cand for t in getsub(b,k)});idx={t:nr+i for i,t in enumerate(ts)}
        caps.extend(cap-sum((t&b)==t for b in link) for t in ts);nr+=len(ts)
        for i,b in enumerate(cand):
            rr.extend(idx[t] for t in getsub(b,k));cc.extend([i]*len(getsub(b,k)));vv.extend([1]*len(getsub(b,k)))
    rr.extend([nr]*len(cand));cc.extend(range(len(cand)));vv.extend([1]*len(cand));A=csc_matrix((vv,(rr,cc)),shape=(nr+1,len(cand)))
    lo=np.r_[np.zeros(nr),target];hi=np.r_[caps,np.inf]
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore',message='Unrecognized options')
        z=milp(-np.ones(len(cand)),integrality=np.ones(len(cand)),bounds=Bounds(0,1),constraints=LinearConstraint(A,lo,hi),options={'time_limit':tlim,'threads':1})
    out=[] if z.x is None else link+[b for b,x in zip(cand,z.x) if x>.5]
    assert len(set(out))==len(out) and all(b.bit_count()==5 for b in out) and all((a&b).bit_count()<=2 for a,b in combinations(out,2))
    return len(cand),int(z.status),out

def main():
    base=[int(x,2) for x in open(sys.argv[1])]; cap=float(sys.argv[2])if len(sys.argv)>2 else 15
    for pts in combinations([p for p in range(N) if sum(b>>p&1 for b in base)==20],2):
        t=time.monotonic();n,rc,out=fit(base,pts,cap);print(json.dumps(dict(points=pts,candidates=n,status=rc,words=len(out),seconds=time.monotonic()-t)),flush=True)
        if len(out)>=70:open('anchor-pair-candidate.txt','w').write(''.join(format(b,'018b')+'\n' for b in out));break
if __name__=='__main__':main()
