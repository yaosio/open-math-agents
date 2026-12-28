#!/usr/bin/env python3
"""Exact refinement of independently checked grouped caps using the actual
2-adic exponent A and forced odd-prime incoming valuations from S(2,A)."""
from verify_certificate import *
def prepare_group(g,opts):
    incoming={(p,a,q):valuation(exponential_sum(p,a),q) for p in g
              for a in opts[p] if a for q in g if p!=q}
    P=[]
    for states in product(*(opts[p] for p in g)):
        room=[]
        for q,b in zip(g,states):
            if b:
                left=b-1-sum(incoming[p,a,q] for p,a in zip(g,states) if p!=q and a)
                if left<0:break
                room.append((q,left))
        else:
            P.append((prod(opts[p][a] for p,a in zip(g,states)),tuple(room)))
    P.sort(reverse=True)
    return P

def extend(path,stop):
    t,ps,groups,opts,_,_,lo=verify(path)
    lam=Q(t+1,t); tail=Q(2*(t-1),2*(t-1)-1)
    st=time.monotonic()
    P=[prepare_group(g,opts) for g in groups]
    unresolved=[]; first3=0; checked=0; cache=[{} for _ in groups]
    for A in range(lo+1,stop+1):
        S=exponential_sum(2,A)
        if S%3==0:first3+=1;continue
        forced={p:valuation(S,p) for p in ps if S%p==0}
        cap=Q(S,2**A)*lam**A*tail
        for i,(g,states) in enumerate(zip(groups,P)):
            sig=tuple((q,forced[q]) for q in g if q in forced)
            if sig not in cache[i]:
                d=dict(sig)
                cache[i][sig]=next(v for v,room in states if all(d.get(q,0)<=r for q,r in room))
            cap*=cache[i][sig]
        checked+=1
        if cap>=2:unresolved.append((A,float(cap),forced))
    first=unresolved[0][0] if unresolved else stop+1
    print(f'Extended exclusion through A={first-1}; tested {checked} candidate exponents, excluded {first3} directly modulo 3; {len(unresolved)} unresolved in [{lo+1},{stop}].')
    print('Unresolved first ten:',unresolved[:10])
    print('Total elapsed',round(time.monotonic()-st,3))
    return unresolved

if __name__=='__main__':extend(sys.argv[1],int(sys.argv[2]))
