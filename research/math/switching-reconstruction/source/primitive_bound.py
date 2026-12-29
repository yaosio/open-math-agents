#!/usr/bin/env python3
"""Exact small arithmetic bridge for the primitive two-graph theorem.
Maroti's classification is the mathematical input; no group/graph enumeration.
"""
from math import factorial,comb,prod
count=0
for n in range(92,512,4):
    bound=3*(1<<(n//2-3))
    u=n*prod(n-2**j for j in range(n.bit_length()-1))
    assert u<bound,(n,u,bound)
    for m in range(2,n+1):
        for k in range(1,m//2+1):
            z=comb(m,k)
            if z>n:break
            v=z;r=1
            while v<n:v*=z;r+=1
            if v==n and not (k==r==1):
                u=factorial(m)**r*factorial(r)
                assert u<bound,(n,m,k,r,u,bound)
                count+=1
print('Verified 105 degree bounds and',count,'non-natural product-action parameters; all strictly below strengthened orbit threshold.')
