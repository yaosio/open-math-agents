"""Exact generic affine line traces in an n by n board, no floating point.
Use the positive shallow slope fundamental domain, rational slope chambers,
and sweep intercept events. All boundary-vertex incidences can be avoided by
a sufficiently small perturbation of any finite open-cell cover.
"""
from fractions import Fraction as F
from math import gcd
from collections import Counter
import sys

def slope_chambers(n):
    # Only possible crossing of intercept events k-si and l-sj
    # occurs at (k-l)/(i-j), 0<s<1.
    return sorted({F(p,q) for q in range(1,n+1) for p in range(q+1)})

def traces(n):
    slopes=slope_chambers(n)
    raw=set()
    words=set()
    # Include trajectories staying in real (unclipped) rows, even if the
    # last row lies just beyond the finite board. Normalize floor at x=0 to 0.
    inner=sum(1<<(n*y+x) for y in range(1,n-1) for x in range(1,n-1))
    for lo,hi in zip(slopes,slopes[1:]):
        s=(lo+hi)/2
        a,d=s.numerator,s.denominator
        # Rational intercept intervals inside (0,1), with exact samples.
        cuts=sorted({0,d}|{(-a*i)%d for i in range(1,n+1)})
        for L,U in zip(cuts,cuts[1:]):
            vals=[(2*a*i+L+U)//(2*d) for i in range(n+1)]
            words.add(tuple(q-p for p,q in zip(vals,vals[1:])))
        # event numerators of b
        events=sorted((d*k-a*i,i) for i in range(n+1) for k in range(n+1))
        assert all(x[0]!=y[0] for x,y in zip(events,events[1:]))
        floors=[-1]*(n+1)
        for _,i in events:
            floors[i]+=1
            mask=0
            for j,(p,q) in enumerate(zip(floors,floors[1:])):
                assert 0<=q-p<=1
                for k in range(max(0,p),min(n-1,q)+1):
                    mask|=1<<(n*k+j)
            if mask: raw.add(mask)

    # D4 orbit (transpose and two independent coordinate reflections)
    def transform(m,t,fx,fy):
        ans=0
        while m:
            b=m&-m; m-=b
            y,x=divmod(b.bit_length()-1,n)
            if t:x,y=y,x
            if fx:x=n-1-x
            if fy:y=n-1-y
            ans|=1<<(n*y+x)
        return ans
    alltraces={transform(m,t,x,y) for m in raw for t in range(2) for x in range(2) for y in range(2)}
    return alltraces, len(raw), len(words), sum(bool(m&inner) for m in alltraces)

def interval_certificate(floors,n):
    """Returns slope interval and witnesses; None on infeasibility."""
    lower=(F(-1),None); upper=(F(1),None)
    l=[None if k==-1 else k for k in floors]
    u=[None if k==n else k+1 for k in floors]
    for i in range(len(floors)):
        for j in range(i+1,len(floors)):
            if l[j] is not None and u[i] is not None:
                lower=max(lower,(F(l[j]-u[i],j-i),(i,j)),key=lambda x:x[0])
            if u[j] is not None and l[i] is not None:
                upper=min(upper,(F(u[j]-l[i],j-i),(i,j)),key=lambda x:x[0])
    return lower,upper

if __name__=='__main__':
    for n in map(int,sys.argv[1:]):
        a,b,c,d=traces(n)
        print(n,'all traces',len(a),'positive shallow',b,'uncensored increment patterns',c,'central traces',d,flush=True)
