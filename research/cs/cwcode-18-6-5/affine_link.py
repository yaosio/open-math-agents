"""Affine plane central link (one degree-20 type). AGL(2,4) subgroup-orbit
packing restricted to residual arcs, with exact point/pair/triple constraints.
"""
import itertools,collections,time,json,sys,os
os.environ.setdefault('OMP_NUM_THREADS','1');os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix
from link_iso import canon
from canonical_pair import subsets

def mul(a,b):
 z=0
 for _ in range(2):
    if b&1:z^=a
    b>>=1;a<<=1
    if a&4:a^=7
 return z
L=[]
for a in range(4):
 for b in range(4):L.append((1<<16)|sum(1<<(4*x+(mul(a,x)^b))for x in range(4)))
for x in range(4):L.append((1<<16)|sum(1<<(4*x+y)for y in range(4)))
assert len(L)==20 and all((a&b).bit_count()<=2 for a,b in itertools.combinations(L,2))

def affine(a,b,c,d,e=0,f=0):
 return tuple(4*(mul(a,x)^mul(b,y)^e)+(mul(c,x)^mul(d,y)^f)for x in range(4)for y in range(4))+(16,17)

def group(gens):
 S={tuple(range(18))};Q=list(S)
 while Q:
    x=Q.pop()
    for g in gens:
        y=tuple(g[i]for i in x)
        if y not in S:S.add(y);Q.append(y)
 return sorted(S)

def solve(name,gens,seconds):
    G=group(gens);C=[sum(1<<i for i in s)for s in itertools.combinations([*range(16),17],5)];C=[b for b in C if all((b&w).bit_count()<=2 for w in L)];seen=set();orbs=[]
    for b in C:
        if b in seen:continue
        orb=tuple(sorted({sum(1<<p[i]for i in range(18)if b>>i&1)for p in G}));seen.update(orb)
        if all((a&b).bit_count()<=2 for a,b in itertools.combinations(orb,2)):orbs.append(orb)
    rr=[];cc=[];vv=[];hi=[];nr=0
    for k,cap in [(3,1),(2,5),(1,20)]:
        U=sorted({t for o in orbs for b in o for t in subsets(b,k)});idx={t:nr+i for i,t in enumerate(U)};hi.extend(cap-sum((t&b)==t for b in L)for t in U);nr+=len(U)
        for i,o in enumerate(orbs):
            ct=collections.Counter(t for b in o for t in subsets(b,k));rr.extend(idx[t]for t in ct);cc.extend([i]*len(ct));vv.extend(ct.values())
    w=np.array([len(o)for o in orbs]);rr.extend([nr]*len(orbs));cc.extend(range(len(orbs)));vv.extend(w);A=csc_matrix((vv,(rr,cc)),shape=(nr+1,len(orbs)))
    import warnings
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore',message='Unrecognized options');r=milp(-w,integrality=np.ones(len(orbs)),bounds=Bounds(0,1),constraints=LinearConstraint(A,np.r_[np.zeros(nr),50],np.r_[hi,np.inf]),options={'time_limit':seconds,'threads':1})
    out=[] if r.x is None else L+[b for o,z in zip(orbs,r.x)if z>.5 for b in o];assert all((a&b).bit_count()<=2 for a,b in itertools.combinations(out,2));print(json.dumps(dict(group=name,order=len(G),candidate_arcs=len(C),orbits=len(orbs),status=int(r.status),words=len(out))),flush=True)
    if len(out)>=70:open('affine-candidate.txt','w').write(''.join(format(b,'018b')+'\n'for b in out));return True
    return False
if __name__=='__main__':
    R=[json.loads(l)for l in open('link-iso-reps.jsonl')];C=canon(L)[0];print('affine type index',next(i for i,B in enumerate(R)if i==17 and canon(B)[0]==C),flush=True)
    t=affine(1,0,0,1,1,0);u=affine(1,0,0,1,2,0);v=affine(1,0,0,1,0,1);r=affine(2,0,0,2);s=affine(2,0,0,1);q=affine(0,1,1,0);h=affine(1,1,0,1)
    for name,gens in [('translations16',[t,u,v,affine(1,0,0,1,0,2)]),('translations4-line',[t,u]),('translations4-plane',[t,v]),('C3-scalar',[r]),('C3-one-axis',[s]),('swap',[q]),('shear',[h]),('C2-translation',[t]),('dihedral',[q,h])]:
        if solve(name,gens,float(sys.argv[1])if len(sys.argv)>1 else 10):break
