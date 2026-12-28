"""Exact integer verification of the t>=5 exclusion, using documented local charge."""
from math import comb
for t in range(5,23):
    s=45-2*t
    b=(s*s+20*s-21)//8
    valid=[]
    for r in range(s//2+1):
        m=s-2*r
        for p in range(min(3*m//2,(m*m+20*m-21)//24)+1):
            lo=max(0,240-10*t-6*r-3*p)
            hi=min((b-4*r-3*p)//2,8*s-11*r-5*p)
            if lo<=hi: valid.append((r,p,lo,hi))
    assert not valid,(t,valid)
print("All t=5..22 ruled out by integer inequalities.")
