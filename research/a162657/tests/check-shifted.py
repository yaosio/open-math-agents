"""Independent exact-integer audit of the two coupon constructions."""
from math import gcd
from itertools import product
from sympy import factorint
def G(p,l): return (p**l-1)//(p-1)
def v(p,n):
    k=0
    while n%p==0: n//=p;k+=1
    return k
def sig(f): 
    z=1
    for r,e in f.items():z*=G(r,e+1)
    return z
def val(f):
    z=1
    for r,e in f.items():z*=r**e
    return z
def D(f):
    z=val(f);return z//gcd(z,sig(f))
T={2:35,3:13,5:2,7:5,11:3,17:1,19:2,31:2,37:2,41:1,43:1,61:1,67:1,73:1,83:1,109:1,127:1,163:1,307:1,331:1,547:2,613:1,1093:1}
H3={2:1,3:2,61:1}
assert sig(T)*2==13*val(T) and D(T)==2
assert sig(H3)==2418 and D(H3)==183
checked=0;forward=0;reverse=0;prime_stock=0;low_root=0
for l in range(3,16):
    for q in factorint(G(13,l-1)):
        q=int(q)
        if q<=1093:continue
        F=G(13,l)
        f={int(r):int(e) for r,e in factorint(F).items()}
        assert F%q==1 and q not in f
        roots=[r for r in f if v(13,r+1)<=1]
        assert roots
        for b in range(1,13):
            u=v(13,G(q,b+1));a=l-u-2
            if a<1:continue
            f0={13:a+u,q:b}
            assert D(f0)!=13**a*q**b
            forward+=u==0;reverse+=u>0
            candidates=[]
            if l%2==0: candidates.append(T)
            if l%3==0:candidates.append(H3)
            if l%2 and l%3:
                assert gcd(F,val(T))==1
                for r in roots:
                    if v(q,r+1)==0:
                        candidates.append({r:1} if v(13,r+1)==1 else {r:1,**T})
                        low_root+=1
                if len(f)==1:
                    prime_stock+=1;assert candidates
            for h in candidates:
                assert not set(h)&{13,q}
                assert v(13,sig(h))==1 and v(q,sig(h))==0 and F%D(h)==0
                assert D({13:a+u+1,q:b,**h})==13**a*q**b
                checked+=1
print('exact coupon witnesses',checked,'forward/reverse targets',forward,reverse,'single-prime stocks',prime_stock,'low-root coupons',low_root)
# Independent generic gate pigeonhole check (not a witness test).
n=0
for d in range(2,31):
  for B,j,k in product(range(1,24),repeat=3):
    if B%d and (B+j)%d==0 and (B+k)%d==0:
       assert (B+j+k)%d!=0;n+=1
print('gate tests',n)
