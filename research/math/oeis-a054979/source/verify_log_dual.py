#!/usr/bin/env python3
"""Independent proof certificate: verify every inequality, every coefficient,
and the rational upper bound on the logarithm. No optimization solver needed."""
from verify_certificate import *
from collections import defaultdict
def log_bounds(x,n=12):
    assert x>=1
    z=(x-1)/(x+1)
    assert 0<=z<1
    lo=2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
    hi=lo+2*z**(2*n+1)/((2*n+1)*(1-z*z))
    return lo,hi
def ceilq(x):return (x.numerator+x.denominator-1)//x.denominator
def valid_row(terms,b,opts):
    # All terms distinct, positive integer coefficients, allowed states.
    assert all(p in opts and a in opts[p] and a!=0 and isinstance(v,int) and v>0 for p,a,v in terms)
    assert len({(p,a) for p,a,v in terms})==len(terms)
    assert isinstance(b,int) and b>=0
    P=sorted({p for p,a,v in terms})
    if len(P)==1 and b==1 and all(v==1 for _,_,v in terms):return 'one-state',0
    if len(P)==len(terms) and b==len(terms)-1 and all(v==1 for _,_,v in terms):
        for q,a,_ in terms:
            if sum(valuation(exponential_sum(p,c),q) for p,c,_ in terms if p!=q)>=a:
                return 'forbidden',0
    # Conditional incoming-valuation aggregate: one receiver variable plus
    # any selected subset of sources, using at most the incoming valuation.
    for q,a,v in terms:
        other=[(p,c,w) for p,c,w in terms if p!=q]
        if len(other)!=len(terms)-1 or v+a-1>b:continue
        if not all(w<=valuation(exponential_sum(p,c),q) for p,c,w in other):continue
        per={}
        for p,c,w in other:per[p]=max(per.get(p,0),w)
        if sum(per.values())<=b:return 'aggregate',0
    # Other rows: independently check every state combination in group.
    assert len(P)<=12
    W={(p,a):v for p,a,v in terms}
    inc={(p,a,q):valuation(exponential_sum(p,a),q) for p in P for a in opts[p] if a for q in P if p!=q}
    checks=0
    for st in product(*(opts[p] for p in P)):
        checks+=1
        v=sum(W.get((p,a),0) for p,a in zip(P,st))
        if v<=b:continue
        assert any(a and sum(inc[p,c,q] for p,c in zip(P,st) if p!=q and c)>=a for q,a in zip(P,st)),(terms,b,st)
    return 'group',checks
def verify(path):
    start=time.monotonic()
    import gzip
    with (gzip.open(path,'rt') if str(path).endswith('.gz') else open(path)) as f:C=json.load(f)
    t=C['cutoff'];scale=C['scale'];den=C['dual_denom']
    assert t%2==0 and t>=6 and isinstance(scale,int) and scale>0 and isinstance(den,int) and den>0
    ps=[p for p in range(5,t) if isprime(p)];opts={p:options(p,t) for p in ps}
    cover=defaultdict(int);obj=0;checks=0;types=defaultdict(int)
    for R in C['rows']:
        w=R['multiplier'];b=R['rhs'];terms=R['terms']
        assert isinstance(w,int) and w>0
        typ,ct=valid_row(terms,b,opts);checks+=ct;types[typ]+=1
        for p,a,v in terms:cover[p,a]+=w*v
        obj+=w*b
    variables=0
    for p,D in opts.items():
        for a,c in D.items():
            if a:
                variables+=1
                upper=log_bounds(c/D[0])[1]
                assert cover[p,a]>=den*ceilq(scale*upper),(p,a,cover[p,a],den*ceilq(scale*upper))
    base=Q(sum(ceilq(10**20*log_bounds(D[0])[1]) for D in opts.values()),10**20)+log_bounds(Q(2*(t-1),2*(t-1)-1))[1]+log_bounds(1+Q(1,2**114))[1]
    gain=Q(obj,scale*den);lam=log_bounds(Q(t+1,t))[1];target=log_bounds(Q(2),n=24)[0]
    A=C['excluded_through']
    assert A>=231 and base+gain+A*lam<target
    while base+gain+(A+1)*lam<target:A+=1
    print('Independent log dual certificate PASS')
    print(f'Cutoff {t}; primes={len(ps)}, states={variables}; rows={dict(types)}, assignments={checks}')
    print(f'Exact exclusion 231<=A<={A}; log bound={float(base+gain+A*lam):.12f}, lower log2={float(target):.12f}')
    print('Elapsed',round(time.monotonic()-start,3),'s')
    return A
if __name__=='__main__':verify(sys.argv[1])
