#!/usr/bin/env python3
"""Tiny arithmetic bridge: eliminate single exceptional group for mu=5,6,7.
Classical binary linear-code MacWilliams identity; no code enumeration.
"""
from math import comb
from fractions import Fraction
for mu in (5,6,7):
    h=2*mu+2
    for d in range(2,h//2+1,2):
        A={0:1,h:1}
        A[d]=A.get(d,0)+(2**mu-1)
        A[h-d]=A.get(h-d,0)+(2**mu-1)
        def K(j,i):
            return sum((-1)**s*comb(i,s)*comb(h-i,j-s) for s in range(j+1) if s<=i and j-s<=h-i)
        B=[Fraction(sum(x*K(j,i) for i,x in A.items()),2**(mu+1)) for j in range(h+1)]
        bad=next(((j,v) for j,v in enumerate(B) if v.denominator!=1 or v<0),None)
        assert bad is not None
        print('mu',mu,'distance',d,'invalid dual coefficient',bad[0],str(bad[1]))
