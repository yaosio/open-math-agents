"""Exact necessary joint conditions: pair-marginal split imbalance costs, character norm excess.
For a 100-word ternary code E3 count and D=405E3−311430; 15F2+8F3+5F6+108R=D.
Use sorted seven single-marginal norm excesses, pair marginals, and all 35 triples.
"""
from itertools import combinations_with_replacement,combinations
from pathlib import Path
from math import comb
from collections import defaultdict
import sys
# Pair projection constraints. Every pair's minimal triple lift excess is charged five times; every triple counts 3 pairs.
P=Path('../scratch-cache');tables=[]
for k in range(4):
 t=defaultdict(list)
 for l in (P/f'pair-marginal-costs-{k}.txt').read_text().splitlines():
  a,b,r,f=map(int,l.split());t[a,b].append((r,f))
 tables.append(t)
for e in range(769,774):
 G=405*e-311430
 for R in range(G//108+1):
  if R//5>=len(tables):continue
  T=tables[R//5];A=sorted({x for a,b in T for x in (a,b)})
  if R<15:A=[x for x in A if x in (0,1,2,4,5,6,8,9,14,21)]
  fmin={k:min(f for r,f in v) for k,v in T.items()};rmin={k:min(r for r,f in v) for k,v in T.items()}
  F1hi=(735+9*R)//15;F1lo=max(0,(735+9*R-(G-108*R)//3+14)//15)
  checked=surv=0;best=9999;example=None
  for p in combinations_with_replacement(A,7):
   s=sum(p)
   if not F1lo<=s<=F1hi:continue
   pairs=list(combinations(p,2))
   if any(k not in fmin for k in pairs):continue
   F2min=sum(fmin[k] for k in pairs);F2max=(735+9*R-15*s)//5
   if F2min>F2max or 5*sum(rmin[k] for k in pairs)>3*R:continue
   checked+=1
   rt=sum(max(rmin[a,b],rmin[a,c],rmin[b,c],0,(a+b+c+fmin[a,b]+fmin[a,c]+fmin[b,c]-21+8)//9) for a,b,c in combinations(p,3))
   best=min(best,rt)
   if rt>R:continue
   # Integer Fourier excess budget and all pair distribution equations.
   for f2 in range(F2min,F2max+1):
    f3=735+9*R-15*s-5*f2
    rem=G-15*f2-8*f3-108*R
    if rem<0 or rem%5:continue
    f6=rem//5
    surv+=1
    if example is None:example=(p,f2,f3,f6)
  print('E3',e,'R',R,'F1',F1lo,F1hi,'profiles',checked,'min triple R',best,'survivors',surv,'example',example,flush=True)
