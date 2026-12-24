#!/usr/bin/env python3
"""Exact subgroup-invariant (3,5) packing search, n=18. Independent verification included."""
import argparse, itertools, json, time, os
os.environ.setdefault('OMP_NUM_THREADS','1'); os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
from collections import Counter
import numpy as np
from scipy.sparse import csc_matrix
from scipy.optimize import milp, Bounds, LinearConstraint
N=18; W=5

def mask(a): return sum(1<<i for i in a)
def subsets(m,k): return (mask(s) for s in itertools.combinations([i for i in range(N) if m>>i&1],k))

def perms(p,c):
    return [[(i//p)*p+(i%p+j)%p if i<p*c else i for i in range(N)] for j in range(p)]

def move(m,perm): return mask(perm[i] for i in range(N) if m>>i&1)
def orbit(m,ps): return tuple(sorted(set(move(m,q) for q in ps)))

def build(p,c):
    ps=perms(p,c); all_triples=list(map(mask,itertools.combinations(range(N),3))); treps={}
    for t in all_triples:
        if t not in treps:
            o=orbit(t,ps); k=o[0]
            treps.update((v,k) for v in o)
    # A block orbit is valid iff its members share no triple. Each selected
    # orbit then consumes at most one copy of every actual triple.
    rows={r:i for i,r in enumerate(sorted(set(treps.values())))}
    seen=set(); blocks=[]; claims=[]
    for s in itertools.combinations(range(N),W):
        m=mask(s)
        if m in seen: continue
        o=orbit(m,ps);seen.update(o)
        ts=[t for b in o for t in subsets(b,3)]
        if len(set(ts)) != len(ts): continue
        blocks.append(o);claims.append(sorted({rows[treps[t]] for t in ts}))
    cols=[]; rr=[]; vals=[]
    for i,r in enumerate(claims):
        rr.extend(r);cols.extend([i]*len(r));vals.extend([1]*len(r))
    weights=np.array([len(o) for o in blocks],dtype=float)
    # Point and pair incidences are constant on group orbits. Use the known
    # A(17,6,4)=20 point bound and disjoint-triple pair bound of 5.
    R=len(rows); caps=[1.]*R
    for k,cap in [(1,20),(2,5)]:
        reps=sorted({orbit(t,ps)[0] for t in map(mask,itertools.combinations(range(N),k))})
        for t in reps:
            for i,o in enumerate(blocks):
                ct=sum((t&m)==t for m in o)
                if ct: rr.append(R);cols.append(i);vals.append(ct)
            caps.append(float(cap));R+=1
    rr.extend([R]*len(blocks));cols.extend(range(len(blocks)));vals.extend(weights)
    mat=csc_matrix((vals,(rr,cols)),shape=(R+1,len(blocks)))
    return blocks,weights,mat,np.array(caps)

def verify(bs):
    assert len(set(bs))==len(bs) and all(b.bit_count()==W and b<1<<N for b in bs)
    assert all((a&b).bit_count()<=2 for a,b in itertools.combinations(bs,2))
    return len(bs)

def main():
    a=argparse.ArgumentParser();a.add_argument('--prime',type=int,required=True);a.add_argument('--cycles',type=int,required=True);a.add_argument('--seconds',type=int,default=60);a.add_argument('--target',type=int,default=70);a.add_argument('--out',default='orbit-tight-results.jsonl');x=a.parse_args()
    t=time.time();b,w,A,caps=build(x.prime,x.cycles)
    print('group',x.prime,x.cycles,'valid orbits',len(b),'triple orbits',A.shape[0]-1,flush=True)
    low=np.r_[[0.]*(A.shape[0]-1),x.target];hi=np.r_[caps,np.inf]
    # Feasibility only, with small deterministic tie objective to guide choices.
    import warnings
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore',message='Unrecognized options')
        r=milp(-w,integrality=np.ones(len(b)),bounds=Bounds(0,1),constraints=LinearConstraint(A,low,hi),options={'time_limit':x.seconds,'threads':1,'mip_rel_gap':0.0})
    chosen=[] if r.x is None else [m for i,o in enumerate(b) if r.x[i]>.5 for m in o]
    n=verify(chosen);print('result',r.status,r.message,'verified words',n,'sec',time.time()-t,flush=True)
    row=dict(p=x.prime,cycles=x.cycles,target=x.target,orbits=len(b),triple_orbits=A.shape[0]-1,status=int(r.status),message=r.message,words=n,seconds=time.time()-t)
    with open(x.out,'a') as f:f.write(json.dumps(row)+'\n')
    if n>=x.target:
        fn=f'candidate-{n}-p{x.prime}-c{x.cycles}.txt';open(fn,'w').write(''.join(format(m,'018b')+'\n' for m in sorted(chosen)));print('Candidate:',fn,flush=True)
if __name__=='__main__':main()
