"""Independent arithmetic replay for the wide core theorem; no proof by sampling."""
from math import gcd
from random import Random
from sympy import primerange,n_order,divisor_sigma
rng=Random(162657)
def val(p,n):
    k=0
    while n%p==0:n//=p;k+=1
    return k
def geom(p,L):return (p**L-1)//(p-1)
def gates(p,q):
    d=p if q%p==1 else int(n_order(q,p))
    e=q if p%q==1 else int(n_order(p,q))
    return d,e,val(p,geom(q,d)),val(q,geom(p,e))
def brute(p,q,d,e,c,f,a,b,j,k):
    # All x+1,y+1 <= 2*(A+B), since valuation of positive L is <= L/2.
    A=a+j+c+1;B=b+k+f+1
    cap=2*(A+B)
    out=set()
    for x in range(a+j,cap):
        w=0 if (x+1)%e else f+val(q,(x+1)//e)
        y=b+k+w
        u=0 if (y+1)%d else c+val(p,(y+1)//d)
        if x==a+j+u:out.add((x,y))
    return out
def modes(d,e,c,f,a,b,j,k):
    out=set()
    for u in (0,c):
        for w in (0,f):
            x=a+j+u;y=b+k+w
            if ((y+1)%d==0)==(u==c) and ((x+1)%e==0)==(w==f):out.add((x,y))
    return out
ps=list(primerange(3,100))
tests=nonunit=0
for _ in range(4000):
    p,q=sorted(rng.sample(ps,2));d,e,c,f=gates(p,q)
    a=rng.randrange(1,max(2,q*e-c-2));b=rng.randrange(1,max(2,p*d-f-2))
    if a+c+3>q*e or b+f+3>p*d:continue
    j=rng.randrange(q*e-a-c-2);k=rng.randrange(p*d-b-f-2)
    actual=brute(p,q,d,e,c,f,a,b,j,k)
    predicted=modes(d,e,c,f,a,b,j,k)
    assert actual==predicted,(p,q,a,b,j,k,actual,predicted)
    # Direct geometric valuations (not LTE) on every reported solution.
    for x,y in actual:
        assert x==a+j+val(p,geom(q,y+1)) and y==b+k+val(q,geom(p,x+1))
    # Independent total zero-credit characterization.
    actual0=brute(p,q,d,e,c,f,a,b,0,0)
    expected=(c%e==0 or f%d==0 or not ((b+1)%d==0 and (a+c+1)%e==0 or (a+1)%e==0 and (b+f+1)%d==0))
    assert bool(actual0)==expected
    for x,y in actual0:
        m=p**x*q**y;assert m//gcd(m,geom(p,x+1)*geom(q,y+1))==p**a*q**b
    tests+=1;nonunit+=int(c>1 or f>1)
print('actual pair core and zero-credit comparisons',tests,'nonunit base',nonunit)
funded=0
for _ in range(500):
    p,q=sorted(rng.sample(ps,2));d,e,c,f=gates(p,q)
    H=rng.randrange(1,20000)
    if gcd(H,p*q)!=1:continue
    sigH=int(divisor_sigma(H));j=val(p,sigH);k=val(q,sigH)
    a=rng.randrange(1,max(2,min(100,q*e-c-j-2)));b=rng.randrange(1,max(2,min(100,p*d-f-k-2)))
    if a+c+j+3>q*e or b+f+k+3>p*d:continue
    F=H//gcd(H,sigH)
    pred={(x,y) for x,y in modes(d,e,c,f,a,b,j,k) if (geom(p,x+1)*geom(q,y+1))%F==0}
    actual=set()
    for x,y in brute(p,q,d,e,c,f,a,b,j,k):
        m=p**x*q**y*H;sg=geom(p,x+1)*geom(q,y+1)*sigH
        if m//gcd(m,sg)==p**a*q**b:actual.add((x,y))
    assert pred==actual
    funded+=1
print('funded fixed H comparisons',funded)
