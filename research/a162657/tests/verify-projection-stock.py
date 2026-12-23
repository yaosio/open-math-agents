from math import gcd,log2,isqrt
from itertools import combinations,product
from sympy import primerange, factorint, divisor_sigma
def sig(n): return int(divisor_sigma(n))
def D(n): return n//gcd(n,sig(n))
def v(p,n):
    a=0
    while n%p==0: a+=1; n//=p
    return a
def G(p,L): return (p**L-1)//(p-1)
count=0
for u in range(1,150):
  for z in range(1,90):
    if gcd(u,z)!=1: continue
    assert D(u*z)==(D(u)//gcd(D(u),sig(z)))*(D(z)//gcd(D(z),sig(u)))
    count+=1
print("coprime projection replay",count)
count=0
for n in range(1,35):
  for q in list(primerange(3,70)):
    if n%q==0: continue
    for ell in list(primerange(2,35)):
      if any(p>=ell for p in factorint(n)): continue
      for k in range(1,min(q,ell)):
        U=n*k
        assert (D(U*q**(ell-1))==n*q**(ell-1)) == (D(U)==n and gcd(q**(ell-1),sig(U))==1)
        count+=1
print("prime-length strip replay",count)
# Exact independent tests of the direct single-anchor model and its linear inversion branches.
count=0; branches=[0,0,0]; binary=0
small=list(primerange(2,28))
for p in [2,3,5,7]:
 for rank in range(0,4):
  for rr in combinations([r for r in small if r!=p],rank):
   for ee in product(range(1,4),repeat=rank):
    H=1; S=1
    for r,e in zip(rr,ee): H*=r**e; S*=G(r,e+1)
    j=v(p,S); w=S//p**j
    for x in range(1,6):
     L=x+j
     # The smallest allowed cofund is exactly H/gcd(H,G(p,L)).
     c=H//gcd(H,G(p,L))
     if c>15: continue
     h=c*G(p,L)//H; A=c*p**x; B=(p-1)*h*w; b=c*w
     assert A*S==B*H+b
     assert w<=A*2**rank and B<=A*2**rank
     for r,e in zip(rr,ee): assert r**e<=w*r**p*(e+1)
     F=1; SF=1; Z=H; SZ=S
     for i in range(rank+1):
      a0=A*SF; delta=B*F-a0
      assert a0*(SZ-Z)==delta*Z+b
      if delta<0:
        assert Z<=b; branches[0]+=1
      elif delta==0:
        assert Z>1 and not (len(rr[i:])==1 and ee[i]==1)
        assert max(rr[i:])<=b; branches[1]+=1
      elif Z>1:
        assert delta*(rr[i]-1)<a0*(2**rank-1); branches[2]+=1
      if i<rank:
        r,e=rr[i],ee[i]; F*=r**e; SF*=G(r,e+1); Z//=r**e; SZ//=G(r,e+1)
     count+=1
     if p==2:
      pure=[]; nonpure=[]
      for r,e in zip(rr,ee):
       s=G(r,e+1); a=v(2,s); t=s//2**a
       if t==1: assert e==1; pure.append((r,a))
       else: nonpure.append((r,e,a,t))
      assert 2**len(nonpure)<=3*A
      K=max(1,(3*A).bit_length()-1); W=3*A*2**K
      assert w<=W
      for r,a in pure:
       if c%r: assert L%a==0 and a<L
      for r,e,a,t in nonpure:
       if e==1 and c%r:
        h0,b0=divmod(L,a)
        assert (2**b0-t**h0)%r==0
        if 4*K*a>=L: assert 2**a<=W**(4*K)
      binary+=1
print("single-anchor arithmetic replay",count,"linear branches",branches,"binary",binary)
