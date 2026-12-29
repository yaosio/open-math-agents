#!/usr/bin/env python3
"""PΓL(2,9) on GF(9) union infinity (encoded 9); x^2=-1."""
import itertools,sys
def add(a,b):return (a%3+b%3)%3+3*((a//3+b//3)%3)
def neg(a):return (-a%3)%3+3*((-(a//3))%3)
def mul(a,b):
    x,y=a%3,a//3;u,v=b%3,b//3
    return ((x*u-y*v)%3)+3*((x*v+y*u)%3)
def inv(a):
    return next(b for b in range(1,9) if mul(a,b)==1)
def div(a,b):return mul(a,inv(b)) if b else 9
def comp(p,q):return tuple(p[q[x]] for x in range(10))
def group():
    H=set()
    for a,b,c,d in itertools.product(range(9),repeat=4):
        if add(mul(a,d),neg(mul(b,c)))==0:continue
        H.add(tuple(div(add(mul(a,x),b),add(mul(c,x),d)) for x in range(9))+(div(a,c),))
    assert len(H)==720
    f=tuple(mul(mul(x,x),x) for x in range(9))+(9,)
    H|={comp(p,f) for p in H}
    assert len(H)==1440
    return sorted(H)
if __name__=='__main__':
    H=group()
    with open(sys.argv[1],'w') as f:
        for p in H:print(''.join(map(str,p)),file=f)
