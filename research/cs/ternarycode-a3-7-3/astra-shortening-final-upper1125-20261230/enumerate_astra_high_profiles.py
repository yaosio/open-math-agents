"""Conditional on Astra shortening and Q=0 valid for E3>=1125.
Enumerate integer histograms with p_i∈{0,6,9,21}, exact moment identity.
Relaxed: no actual code claimed, no cutoff below1125."""
from fractions import Fraction as Q
from itertools import combinations_with_replacement as cwr
from math import comb
from collections import Counter
from pathlib import Path
import json,sympy as s
P=Path('../scratch-cache')
K=lambda k,d:sum((-1)**j*2**(k-j)*comb(d,j)*comb(7-d,k-j) for j in range(k+1) if j<=d and 0<=k-j<=7-d)
A=s.Matrix([[1]*4]+[[2*K(k,d) for d in range(4,8)] for k in (1,3,4)]).inv();A=[[Q(int(a.p),int(a.q)) for a in row] for row in A.tolist()]
L=[(777,1136),(1260,1752),(481,1411),(959,1770),(46,347)]
H=[]
for e in range(1130,1124,-1):
 cnt=Counter()
 for p in cwr((0,6,9,21),7):
  F1=sum(p);G=90090+10*F1-81*e
  if G<0:continue
  for F7 in range(0,G//5+1,3):
   if 0<F7<21:continue
   for F3 in range(0,(G-5*F7)//3+1,3):
    q=G-3*F3-5*F7
    if q%6:continue
    F4=q//2;rhs=[4950-e]+[6*f-99*K(k,0)-2*e*K(k,3) for k,f in ((1,F1),(3,F3),(4,F4))]
    a=[sum(x*y for x,y in zip(row,rhs)) for row in A]
    if any(v.denominator!=1 for v in a):continue
    E=(e,*map(int,a))
    if not all(l<=v<=h for (l,h),v in zip(L,E)):continue
    F=[Q(99*K(k,0)+2*sum(E[d-3]*K(k,d) for d in range(3,8)),6) for k in range(1,8)]
    if any(x.denominator!=1 or x<0 for x in F):continue
    F=list(map(int,F));assert F[0]==F1 and F[2]==F3 and F[3]==F4 and F[6]==F7
    if any(x%3 for x in F):continue
    cnt[p]+=1;H.append((p,E,F,G))
 print(e,'profiles',sum(cnt.values()),'p counts',cnt)
json.dump(H,open(P/'astra-high-Q0-profiles.json','w'))
