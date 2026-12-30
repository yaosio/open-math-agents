"""Exact bounded integer normal or minimal forbidden witness, for integer centers.
O(k^2) rational comparisons, O(k) space. No solver or floating precision.
Returns ("normal", (A,B)) with every ordered projection width < |A|+|B|,
or ("triple", pts) with abs det >= max Manhattan distance,
or ("rectangle", pts) for a thin rectangle with all triples feasible.
The normal norm is at most 4*max coordinate span (except a singleton -> 1).
"""
from fractions import Fraction
from itertools import combinations

def sign(p,q):
    t=(q[0]-p[0])*(q[1]-p[1])
    return (t>0)-(t<0)

def det(p,q,r):
    return (q[0]-p[0])*(r[1]-p[1])-(q[1]-p[1])*(r[0]-p[0])

def diameter(p,q,r):
    return max(abs(a[0]-b[0])+abs(a[1]-b[1])
               for a,b in combinations((p,q,r),2))

def badtriple(T):
    assert len(set(T))==3 and abs(det(*T))>=diameter(*T)>0,T
    return "triple",tuple(T)

def solve(points):
    P=sorted(set(points))
    if len(P)<=1: return "normal",(1,0)
    rise=fall=None
    for p,q in combinations(P,2):
        s=sign(p,q)
        if s>0 and rise is None:rise=(p,q)
        if s<0 and fall is None:fall=(p,q)
        if rise is not None and fall is not None:break
    if rise and fall:
        T=list(dict.fromkeys(rise+fall))
        if len(T)==3:return badtriple(T)
        for p,q in combinations(T,2):
            s=sign(p,q)
            if (p in rise and q in rise) or (p in fall and q in fall):continue
            if s:
                opposing=fall if s>0 else rise
                V=list(dict.fromkeys((p,q)+opposing))
                return badtriple(V)
        dx=max(p[0] for p in T)-min(p[0] for p in T)
        dy=max(p[1] for p in T)-min(p[1] for p in T)
        assert dx>0 and dy>0
        if dx>1 and dy>1:return badtriple(T[:3])
        return "rectangle",tuple(T)
    if not rise and not fall:
        if all(p[0]==P[0][0] for p in P):return "normal",(1,0)
        assert all(p[1]==P[0][1] for p in P)
        return "normal",(0,1)
    reflection=-1 if fall else 1
    # Sort increasing on both coordinates after reflection. Keep reverse map.
    Q=sorted((x,reflection*y) for x,y in P)
    low,high=Fraction(0),Fraction(1)
    # Keep un-reduced endpoint denominators: exact mediant works either way.
    lo_pair=hi_pair=None
    for i,j in combinations(range(len(Q)),2):
        x,y=Q[i];u,v=Q[j]
        dx,dy=u-x,v-y
        assert dx>=0 and dy>=0 and dx+dy>0
        l=dx+dy
        a,b=Fraction(dy-1,l),Fraction(dy+1,l)
        if a>low:low,lo_pair=a,(i,j)
        if b<high:high,hi_pair=b,(i,j)
    if low<high:
        N=low.numerator+high.numerator
        D=low.denominator+high.denominator
        return "normal",(N,-reflection*(D-N))
    # A simultaneous forbidden rise and fall at a rational parameter.
    assert lo_pair is not None and hi_pair is not None
    u=low
    V=[u*x-(1-u)*y for x,y in Q]
    p,q=hi_pair;r,s=lo_pair
    assert V[q]-V[p]>=1 and V[r]-V[s]>=1
    if p>r:
        # Negate projections, interchange rise/fall.
        V=[-v for v in V];p,q,r,s=r,s,p,q
    if q<=s:
        j=q if V[q]>=V[r] else r
        T=p,j,s
    elif V[s]>=V[p]:
        T=p,r,s
    else:
        T=r,s,q
    assert T[0]<T[1]<T[2],(Q,T,V,p,q,r,s)
    return badtriple([(Q[i][0],reflection*Q[i][1]) for i in T])

def verify(P,answer):
    ty,data=answer
    if ty=="normal":
        A,B=data;d=abs(A)+abs(B)
        span=max((max(p[k] for p in P)-min(p[k] for p in P) for k in (0,1)),default=0) if P else 0
        assert 0<d<=max(1,4*span)
        V=[A*x+B*y for x,y in P]
        assert not V or max(V)-min(V)<d,(P,answer)
    else:
        assert set(data)<=set(P)
        if ty=="triple":assert abs(det(*data))>=diameter(*data)>0
        else:
            xs={x for x,y in data};ys={y for x,y in data}
            assert len(xs)==len(ys)==2 and len(data)==4
            assert min(max(xs)-min(xs),max(ys)-min(ys))==1
    return ty=="normal"

if __name__=="__main__":
    import random
    import time
    from pathlib import Path
    # Independent prior rational sector oracle, import function without CLI.
    source=(Path(__file__).with_name("transversal_witnesses.py")).read_text()
    ns={};exec(source.split("for n in map(")[0],ns)
    oracle=ns["has_transversal"]
    start=time.monotonic()
    P=[(x,y) for x in range(4) for y in range(4)]
    counts={}
    for mask in range(1<<len(P)):
        Q=[p for i,p in enumerate(P) if mask>>i&1]
        answer=solve(Q);ok=verify(Q,answer)
        assert ok==oracle(Q),(Q,answer)
        counts[answer[0]]=counts.get(answer[0],0)+1
    print("exhaustive 4x4:",counts,"elapsed",round(time.monotonic()-start,3),flush=True)
    rng=random.Random(361)
    for _ in range(5000):
        n=rng.randrange(2,101);k=rng.randrange(0,30)
        Q=list({(rng.randrange(n),rng.randrange(n)) for _ in range(k)})
        a=solve(Q);assert verify(Q,a)==oracle(Q)
    # Generate monotone chains to exercise rational cut peak/trough cases.
    for _ in range(10000):
        Q=[(0,0)]
        for j in range(rng.randrange(1,25)):
            x,y=Q[-1]
            Q.append((x+rng.randrange(4),y+rng.randrange(4)))
        Q=list(set(Q))
        a=solve(Q);assert verify(Q,a)==oracle(Q),(Q,a)
    print("15,000 randomized cases agreed with independent oracle; all witnesses checked")
