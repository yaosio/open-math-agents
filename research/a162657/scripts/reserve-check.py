"""Independent exact modular and integer checks; the theorems are Lean proofs."""
from math import gcd,lcm,prod
from fractions import Fraction
from random import Random
from sympy import isprime,primerange,factorint,n_order
rng=Random(162657)
def geommod(s,L,m):
    return ((pow(s,L,m*(s-1))-1)//(s-1))%m
def v(p,n):
    assert n>0
    e=0
    while n%p==0:e+=1;n//=p
    return e
def vg(r,s,L):
    k=0
    while geommod(s,L,r**(k+1))==0:k+=1
    return k
def G(s,L):return (s**L-1)//(s-1)
# Cubic bound for random arbitrary powered blocks, exact integers.
ps=list(primerange(2,100))
for _ in range(4000):
    ex={p:rng.randint(1,10) for p in rng.sample(ps,rng.randrange(len(ps)+1))}
    H=prod(p**e for p,e in ex.items());sig=prod(G(p,e+1) for p,e in ex.items())
    K=sum(p>=5 for p in ex)
    assert sig**3<=54*max(1,K)*H**3
print('rank tests',4000)
# Primitive odd layers: actual exact factorizations for small inputs.
nc=0
for q in [3,7,11,19,23,31]:
    for i in range(3):
        x=q**(3**i);C=x*x-x+1
        ff=factorint(C)
        rr=[int(r) for r in ff if r!=3]
        assert rr
        for r in rr:
            assert int(n_order(q,r))==2*3**(i+1) and (r+1)%q!=0
        nc+=1
print('primitive layers',nc)
# Both parity strips: verify all exact valuation ledgers via modular arithmetic
# without materializing q^b, where b can have thousands of digits.
tests=0
for p,q in [(3,5),(3,7),(3,11),(5,7),(5,13),(7,13)]:
    L=lcm(p-1,q-1)
    E=L*q*p-1
    roots=[]
    r=2*q+1
    while len(roots)<E:
        if r>q and isprime(r):roots.append(r)
        r+=4*q
    assert all(r%4==3 and r%q==1 for r in roots)
    W=2*prod(r*((r-1)//2) for r in roots)
    assert W%4==2
    R=prod(roots);sigR=prod(r+1 for r in roots)
    for T in [L,L*q]:
        k=vg(q,2,T);B=W;b=B-k-1
        assert b>0 and vg(q,2,T*p)==k and vg(p,2,T*p)==vg(p,2,T)+1
        assert all(geommod(q,B,r)==0 for r in roots)
        assert v(2,sigR)>=T*p-1 and v(q,sigR)==0
        for a in [1,2,3,13,127]:
            u=vg(p,q,B);J=v(p,sigR)
            S=T if vg(q,p,a+u+J+vg(p,2,T)+1)==0 else T*p
            h=S-1;x=a+u+J+vg(p,2,S);y=b+k
            assert vg(q,p,x+1)==0
            assert x-(vg(p,q,y+1)+v(p,sigR)+vg(p,2,S))==a
            assert y-(vg(q,p,x+1)+v(q,sigR)+vg(q,2,S))==b
            assert v(2,sigR)>=h
            tests+=1
print('exact modular funded source-strip witnesses',tests)
# Strict certified lower bound for exp(329/8), as used for p=331.
x=Fraction(329,8);term=Fraction(1);s=term
for n in range(1,101):
    term=term*x/n;s+=term
assert s>7*10**17
print('p=331 exponential lower bound > 7e17 certified by rational Taylor sum')
# One paid q-credit coupon toggles source parity at a binary budget depending only on p.
coupons=0
for p,q in [(3,5),(3,7),(3,11),(5,7),(5,13),(7,13),(7,31)]:
    L=p-1
    T=L if vg(q,2,L)==vg(q,2,L*p) else L*p
    k=vg(q,2,T)
    E=T*p-1
    roots=[]
    r=2*q+1
    while len(roots)<E:
        if r>q and isprime(r):roots.append(r)
        r+=4*q
    r=4*q-1
    while r<=max(roots) or not isprime(r):r+=4*q*q
    assert r%4==3 and v(q,r+1)==1 and r not in roots
    W=2*prod(s*((s-1)//2) for s in roots+[r])
    assert W%4==2
    for delta in (0,1):
        charged=roots+([r] if delta else [])
        sigR=prod(s+1 for s in charged);B=W;b=B-k-delta-1
        assert v(q,sigR)==delta and v(2,sigR)>=T*p-1
        assert all(geommod(q,B,s)==0 for s in charged)
        for a in (1,5,11,31,127):
            u=vg(p,q,B);J=v(p,sigR)
            S=T if vg(q,p,a+u+J+vg(p,2,T)+1)==0 else T*p
            h=S-1;x=a+u+J+vg(p,2,S);y=b+k+delta
            assert vg(q,p,x+1)==0
            assert x-(vg(p,q,y+1)+v(p,sigR)+vg(p,2,S))==a
            assert y-(vg(q,p,x+1)+v(q,sigR)+vg(q,2,S))==b
            assert v(2,sigR)>=h
            coupons+=1
print('exact modular small-budget parity coupon witnesses',coupons)
