"""Exact local formula diagnostic; ordinary proof in notes."""
from math import isqrt
for ell in range(2,1000):
    if any(ell%d==0 for d in range(2,isqrt(ell)+1)):continue
    for n in range(0,6*ell,6):
        N=n-4
        nu=len({0,(-4)%ell,N%ell,(N+4)%ell})
        want=1 if ell==2 else 2 if ell==3 or n%ell==0 else 3 if (n-4)%ell==0 or (n+4)%ell==0 else 4
        assert nu==want and nu<ell,(ell,n,nu,want)
print("All local residue counts checked for prime moduli below 1000 and all multiple-six classes.")
