"""Exact transversal test of open unit grid squares, indexed by integer centers.
For normalized normal (a, ±(1-a)), 0≤a≤1, feasibility is a strict family of
pairwise linear inequalities, namely projected width <1.
"""
from fractions import Fraction as F
from itertools import combinations
import sys

def has_transversal(P):
    if len(P)<=2:return True
    for sign in (-1,1):
        lo,hi=F(0),F(1)
        possible=True
        for (x,y),(u,v) in combinations(P,2):
            B=sign*(y-v); A=(x-u)-B
            if A==0:
                if abs(B)>=1:possible=False;break
            else:
                a,b=F(-1-B,A),F(1-B,A)
                lo=max(lo,min(a,b));hi=min(hi,max(a,b))
                if lo>=hi:possible=False;break
        if possible and lo<hi:return True
        # Strict width and continuity ensure that a feasible endpoint
        # a=0 or a=1 has feasible points just inside the interval.
    return False

def find(n):
    grid=[(x,y) for x in range(n) for y in range(n)]
    prev=set()
    for k in range(3,6):
        good=set(); examples=[]
        for c in combinations(grid,k):
            # Translation normalize, preserving lexicographic order.
            sx=min(p[0] for p in c);sy=min(p[1] for p in c)
            if sx or sy:continue
            if k>3:
                def norm(t):
                    a=min(p[0] for p in t);b=min(p[1] for p in t)
                    return tuple((x-a,y-b) for x,y in t)
                if any(norm(t) not in prev for t in combinations(c,k-1)):continue
            if has_transversal(c):good.add(c)
            else:examples.append(c)
        # Important: for the next step we require full family of feasible
        # k-sets; all subsets of a feasible k-set are feasible too.
        print(n,k,'normalized minimal obstructions',len(examples),
              'example',examples[:1], 'transversal families',len(good),flush=True)
        prev=good
for n in map(int,sys.argv[1:]):find(n)
