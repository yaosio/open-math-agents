#!/usr/bin/env python3
"""Exact independent controls of the rectangular count and all-n generating functions."""
from fractions import Fraction
from itertools import combinations
from math import comb
def T(n,d):
    q=n//d
    return q*n-d*q*(q+1)//2
def count(m,n):
    return comb(m*n,4)-(n*T(m,2)+m*T(n,2))*(m*n-3)+n*(T(m,3)+2*T(m,4))+m*(T(n,3)+2*T(n,4))
def brute(m,n):
    def bad(triple):
        a,b,c=sorted(triple)
        return ((a[0]==b[0]==c[0] and a[1]+c[1]==2*b[1]) or
                (a[1]==b[1]==c[1] and a[0]+c[0]==2*b[0]))
    return sum(not any(map(bad,combinations(s,3))) for s in combinations([(i,j) for i in range(m) for j in range(n)],4))
for m in range(1,8):
    for n in range(1,8):
        assert brute(m,n)==count(m,n),(m,n)
print("49 rectangular grids through 7x7 checked directly")
# Polynomial identity for every residue r: evaluate polynomial (degree <=8)
# at 9 distinct integer arguments, enough by the polynomial root theorem.
def scaled(n):
    return n**8-6*n**6-12*n**5+35*n**4+56*n**3-150*n**2+16*n*(n%3!=0)+48*n*(n%4==2)+(-12*n**3+72*n)*(n%2==1)
for r in range(12):
    for q in range(9):
        n=12*q+r
        assert 24*count(n,n)==scaled(n)
print("12 degree-8 polynomial identities proven by 9 exact evaluations each")
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
den=[1]
for p,e in [([1,-1],9),([1,1],4),([1,0,1],2),([1,1,1],2)]:
    for _ in range(e):den=mul(den,p)
num=[0,0,1,87,1351,7043,23072,52978,95887,138345,166488,164998,137795,94181,52940,23010,7601,1647,251,15,-10]
def coeff(n):
    return sum(den[k]*count(n-k,n-k) for k in range(min(n,len(den)-1)+1))
for n in range(22):assert coeff(n)==(num[n] if n<len(num) else 0),(n,coeff(n))
for r in range(12):
    b=22+((r-22)%12)
    for q in range(9):assert coeff(b+12*q)==0
print("Exact polynomial root certificate for all coefficients >=22; numerator matches through 21.")
print("den =",den)
