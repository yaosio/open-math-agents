"""Derived numerical path sets from Figure 2, Alkauskas, arXiv:2611.12329.
Treat the published construction as data (not a valid line cover).
Compare each path to all exact generic actual line traces of its type.
Search locally for a true cover with one line replacing each of 17 paths.
"""
import json,sys
from collections import defaultdict
from fractions import Fraction as F
from pathlib import Path
from affine_traces import slope_chambers
ROOT=Path(__file__).resolve().parents[1]
n=19; N=n-1
def load_paths():
    arr=[]
    for color,links in [(0,[(0,10),(10,11),(1,12),(8,13)]),(1,[]),(2,[(0,3),(1,4)])]:
        comps=json.loads((ROOT/f'scratch-cache/path-components-{color}.json').read_text())
        roots=list(range(len(comps)))
        def root(i):
            while roots[i]!=i:i=roots[i]
            return i
        for a,b in links:roots[root(b)]=root(a)
        merged=defaultdict(list)
        for i,comp in enumerate(comps):merged[root(i)].extend(comp)
        for C in merged.values():
            P=sorted((x,N-y) for x,y in C)
            assert len(P)==len(set(P))
            sign=1 if color==0 else -1
            P.sort(key=lambda p:p[0]+sign*p[1])
            assert all(abs(x-u)+abs(y-v)==1 for (x,y),(u,v) in zip(P,P[1:]))
            # AS or DS has no two consecutive vertical moves; DT no consecutive horizontal moves.
            typ='AS' if color==0 else ('DT' if color==1 else 'DS')
            steps=[int(x==u) for (x,y),(u,v) in zip(P,P[1:])]
            prohibited=0 if typ=='DT' else 1
            assert not any(a==b==prohibited for a,b in zip(steps,steps[1:]))
            arr.append((typ,P))
    assert len(arr)==17 and len(set(p for _,P in arr for p in P))==n*n
    return arr
def traces_AS():
    cuts=slope_chambers(n)
    raw=set()
    for lo,hi in zip(cuts,cuts[1:]):
        s=(lo+hi)/2; a,d=s.numerator,s.denominator
        events=sorted((d*k-a*i,i) for i in range(n+1) for k in range(n+1))
        floors=[-1]*(n+1)
        for _,i in events:
            floors[i]+=1
            mask=0
            for j,(p,q) in enumerate(zip(floors,floors[1:])):
                for k in range(max(0,p),min(n-1,q)+1):mask|=1<<(n*k+j)
            if mask:raw.add(mask)
    inner=sum(1<<(n*y+x) for y in range(1,N) for x in range(1,N))
    return {m for m in raw if m&inner}
def transform(m,transpose,flip_y):
    a=0
    while m:
        b=m&-m;m-=b;y,x=divmod(b.bit_length()-1,n)
        if transpose:x,y=y,x
        if flip_y:y=N-y
        a|=1<<(n*y+x)
    return a
def main(k,seconds):
    import numpy as np
    from scipy.sparse import csc_matrix
    from scipy.optimize import milp,Bounds,LinearConstraint
    arr=[(typ,[tuple(q) for q in P]) for typ,P in json.loads((ROOT/'source/data/alkauskas-figure2-derived-paths.json').read_text())]
    assert len(arr)==17 and len(set(p for _,P in arr for p in P))==n*n
    for typ,P in arr:
        P.sort(key=lambda q:q[0]+(1 if typ=='AS' else -1)*q[1])
        assert all(abs(x-u)+abs(y-v)==1 for (x,y),(u,v) in zip(P,P[1:]))
    S=traces_AS();types={'AS':S,'DS':{transform(m,False,True) for m in S},'DT':{transform(m,True,True) for m in S}}
    masks=[sum(1<<(n*y+x) for x,y in ps) for typ,ps in arr]
    opts=[]
    for i,(typ,ps) in enumerate(arr):
        P=masks[i];other=0
        for j,m in enumerate(masks):
            if j!=i:other|=m
        priv=P&~other
        def rank(x):
            return (P&~x).bit_count()*2 + (priv&~x).bit_count()*4 + (x&~P).bit_count()
        options=sorted(types[typ],key=lambda x:(rank(x),-(x&P).bit_count(),x))[:k]
        opts.append(options)
        best=options[0]
        print(i,typ,len(ps),'private',priv.bit_count(),'best misses',(P&~best).bit_count(),'private missed',(priv&~best).bit_count(), 'best score',rank(best),flush=True)
    if seconds<0:
        # Exact SAT formulation, sequential at-most-one per slot.
        V=0;clauses=[];owners=[[] for _ in range(n*n)];actual={}
        for os in opts:
            xs=[]
            for m in os:
                V+=1;xs.append(V);actual[V]=m
                while m:
                    bit=m&-m;m-=bit;owners[bit.bit_length()-1].append(V)
            clauses.append(xs)
            prev=None
            for x in xs[:-1]:
                V+=1
                clauses.append([-x,V])
                if prev is not None:
                    clauses.append([-prev,V]);clauses.append([-prev,-x])
                prev=V
            if prev is not None:clauses.append([-prev,-xs[-1]])
        clauses.extend(owners)
        path=ROOT/'scratch-cache/path-neighborhood.cnf'
        with path.open('w') as f:
            f.write(f'p cnf {V} {len(clauses)}\n')
            for cs in clauses:f.write(' '.join(map(str,cs))+' 0\n')
        (ROOT/'scratch-cache/path-neighborhood-map.json').write_text(json.dumps(actual))
        print('CNF vars,clauses',V,len(clauses),flush=True)
        return
    # Maximize covered cells; if fully covered, independently verify exact bitsets.
    # One actual line per relaxed slot, binary U for uncovered cells.
    Arows=[];Aptr=[0];cost=[];actual=[]
    for i,options in enumerate(opts):
        for m in options:
            Arows.append(n*n+i);bits=m
            while bits:
                b=bits&-bits;bits-=b;Arows.append(b.bit_length()-1)
            Aptr.append(len(Arows));cost.append(0);actual.append(m)
    num=len(actual)
    for j in range(n*n):
        Arows.append(j);Aptr.append(len(Arows));cost.append(1)
    A=csc_matrix((np.ones(len(Arows)),Arows,Aptr),shape=(n*n+len(opts),len(cost)))
    low=np.ones(A.shape[0]);up=np.r_[np.full(n*n,np.inf),np.ones(len(opts))]
    print('vars',A.shape[1],'incidences',A.nnz,flush=True)
    # Exact rational separating witness from continuous relaxation dual.
    from scipy.optimize import linprog
    LP=linprog(cost,A_ub=-A[:n*n,:],b_ub=-np.ones(n*n),A_eq=A[n*n:,:],b_eq=np.ones(len(opts)),bounds=(0,None),method='highs')
    if LP.success:
        w=np.maximum(0,-LP.ineqlin.marginals)
        scale=10**6;weights=[max(0,round(float(z)*scale)) for z in w]
        def value(m):
            ans=0
            while m:
                b=m&-m;m-=b;ans+=weights[b.bit_length()-1]
            return ans
        maxima=[max(value(m) for m in os) for os in opts]
        gap=sum(weights)-sum(maxima)
        print('LP holes',LP.fun,'integer dual gap',gap,'scale',scale,flush=True)
        if gap>0:
            (ROOT/'scratch-cache/path-neighborhood-weight-certificate.json').write_text(json.dumps({'weights':weights,'maxima':maxima,'gap':gap,'scale':scale,'k':k}))
        if seconds==0:return
    res=milp(cost,integrality=np.ones(len(cost)),bounds=Bounds(0,1),
        constraints=LinearConstraint(A,low,up),options={'time_limit':seconds,'mip_rel_gap':0})
    print(res.message,'objective',res.fun,'dual',getattr(res,'mip_dual_bound',None),flush=True)
    if res.x is not None:
        selected=[actual[j] for j in range(num) if res.x[j]>.5];u=0
        assert len(selected)==17
        for m in selected:u|=m
        holes=[(j%n,j//n) for j in range(n*n) if not u>>j&1]
        print('verified holes',holes,flush=True)
        (ROOT/'scratch-cache/path-neighborhood-incumbent.json').write_text(json.dumps({'selected':selected,'holes':holes,'k':k}))
if __name__=='__main__':main(int(sys.argv[1]),float(sys.argv[2]))
