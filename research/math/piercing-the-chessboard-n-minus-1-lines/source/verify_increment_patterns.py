"""Independent exact enumeration of mechanically realizable binary increments.
An uncensored prefix of floor values imposes a strict slope interval;
append all two possible next rows, propagate against each previous row.
"""
from fractions import Fraction as F
from math import gcd
import sys
def count(n):
    nodes=[0]*(n+1)
    def rec(floors,lo,hi):
        j=len(floors)
        nodes[j-1]+=1
        if j>n:return
        for q in (floors[-1],floors[-1]+1):
            a,b=lo,hi
            for i,p in enumerate(floors):
                a=max(a,F(q-p-1,j-i))
                b=min(b,F(q-p+1,j-i))
            if a<b: rec(floors+[q],a,b)
    rec([0],F(0),F(1))
    expected=1+sum((n+1-q)*sum(gcd(p,q)==1 for p in range(1,q+1)) for q in range(1,n+1))
    assert nodes[-1]==expected
    return nodes[-1],sum(nodes)
for n in map(int,sys.argv[1:]):
    c,t=count(n); print(n,c,2**n,t,flush=True)
