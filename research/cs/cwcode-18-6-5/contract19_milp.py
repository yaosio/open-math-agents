#!/usr/bin/env python3
"""Contraction allowing intact blocks to be replaced/dropped: exact set-packing MILP.
Each candidate is a 5-subset inheriting all four surviving points of a damaged 19-point block,
or one of the unaffected blocks. No more than one word per damaged block follows from triple packing.
"""
import os
os.environ.setdefault('OMP_NUM_THREADS','1');os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
from contract19 import build, trs
import numpy as np, random,time,itertools,json,warnings
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix

def solve(base):
    intact=[b for b in base if not b>>18&1]
    short=[b&((1<<18)-1) for b in base if b>>18&1]
    c=sorted(set(intact+[b|1<<i for b in short for i in range(18) if not b>>i&1]))
    ts={t:i for i,t in enumerate(sorted({t for b in c for t in trs(b)}))};rows=[];cols=[]
    for i,b in enumerate(c):
        for t in trs(b):rows.append(ts[t]);cols.append(i)
    R=len(ts);rows.extend([R]*len(c));cols.extend(range(len(c)))
    A=csc_matrix((np.ones(len(rows)),(rows,cols)),shape=(R+1,len(c)))
    lo=np.r_[np.zeros(R),70];hi=np.r_[np.ones(R),np.inf]
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore',message='Unrecognized options')
        r=milp(-np.ones(len(c)),integrality=np.ones(len(c)),bounds=Bounds(0,1),constraints=LinearConstraint(A,lo,hi),options={'time_limit':2,'threads':1})
    bs=[] if r.x is None else [b for b,z in zip(c,r.x) if z>.5]
    assert len(set(bs))==len(bs) and all((a&b).bit_count()<=2 for a,b in itertools.combinations(bs,2))
    return bs,int(r.status),len(c)

def main():
    oo=build();rng=random.Random(20261225);seen=set();hist={};t0=time.monotonic();count=0
    while time.monotonic()-t0<90:
        inds=[];mask=0;ids=list(range(len(oo)));rng.shuffle(ids)
        for i in ids:
            if not oo[i][0]&mask:inds.append(i);mask|=oo[i][0]
            if len(inds)==4:break
        if len(inds)<4:continue
        k=tuple(sorted(inds))
        if k in seen:continue
        seen.add(k);base=[b for i in k for b in oo[i][1]];bs,status,n=solve(base);count+=1;hist[status]=hist.get(status,0)+1
        if len(bs)>=70:
            open('contract-milp-candidate.txt','w').write(''.join(format(b,'018b')+'\n' for b in bs));print('FOUND',len(bs),k,flush=True);break
        if count%25==0:print('tested',count,'status histogram',hist,flush=True)
    print('done',count,hist,'seconds',time.monotonic()-t0,flush=True)
if __name__=='__main__':main()
