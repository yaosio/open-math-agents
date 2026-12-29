"""Exact necessary profile constraints from centered quadratic Fourier norm residues.
Each six-support torus independently minimizes over all sign choices and unknown graph edges.
All costs are integer, no numerical optimizer. This is a relaxation, not a sufficient test.
"""
from itertools import combinations_with_replacement,combinations
from pathlib import Path
from collections import defaultdict
import numpy as np,sys
path=Path('../scratch-cache');table=np.full((3**15,3),255,np.uint8);powers=[3**(14-i) for i in range(15)]
for l in (path/'quadratic-torus-cost.txt').read_text().splitlines():
 m,*w=map(int,l.split());code=sum(powers[i] for i in range(15) if m>>i&1);table[code]=w
Z=table.reshape((3,)*15+(3,))
for i in range(15):
 def sl(v):return (slice(None),)*i+(v,)
 Z[sl(2)]=np.minimum(Z[sl(0)],Z[sl(1)])
T=[]
for k in range(4):
 t=defaultdict(set)
 for l in (path/f'pair-marginal-quadratic-{k}.txt').read_text().splitlines():
  a,b,r,g,f=map(int,l.split());t[a,b].add((r,g,f))
 T.append(t)
edges=list(combinations(range(7),2));tri=list(combinations(range(7),3));subedges=[[j for j,(a,b) in enumerate(edges) if i not in (a,b)] for i in range(7)]
for e in map(int,sys.argv[1:] or ['772']):
 G=405*e-311430
 for R in range(min(19,G//108)+1):
  if R//5>=len(T):continue
  tt=T[R//5];A=sorted({x for a,b in tt for x in (a,b)})
  if R<15:A=[x for x in A if x in (0,1,2,4,5,6,8,9,14,21)]
  fmin={k:min(f for r,g,f in v) for k,v in tt.items()};rmin={k:min(r for r,g,f in v) for k,v in tt.items()};gmin={k:next(iter(GG)) if len(GG:={g for r,g,f in v})==1 else 2 for k,v in tt.items()}
  F1hi=(735+9*R)//15;F1lo=max(0,(735+9*R-(G-108*R)//3+14)//15)
  before=after=0;profiles=set();best=9999;ex=None
  for p in combinations_with_replacement(A,7):
   s=sum(p)
   if not F1lo<=s<=F1hi:continue
   pp=list(combinations(p,2))
   if any(k not in fmin for k in pp):continue
   lo=sum(fmin[k] for k in pp);hi=(735+9*R-15*s)//5
   if lo>hi or 5*sum(rmin[k] for k in pp)>3*R:continue
   rt=sum(max(rmin[a,b],rmin[a,c],rmin[b,c],0,(a+b+c+fmin[a,b]+fmin[a,c]+fmin[b,c]-21+8)//9) for a,b,c in combinations(p,3))
   if rt>R:continue
   gs=[gmin[k] for k in pp];qmin=sum(int(table[sum(powers[j]*gs[k] for j,k in enumerate(subedges[i])),(-s+p[i])%3]) for i in range(7));best=min(best,qmin)
   for f2 in range(lo,hi+1):
    f3=735+9*R-15*s-5*f2;rem=G-15*f2-8*f3-108*R
    if rem<0 or rem%5:continue
    f6=rem//5;before+=1
    if f6<qmin or (f6<40 and f6 not in (0,21,24,30,33)):continue
    if f6<40 and (len({a%3 for a in p})!=1 or any(not any(g==0 for r,g,f in tt[k]) for k in pp)):continue
    # Fourier F6 sum of 224 conjugate charges; mod3 always zero.
    if f6%3:continue
    after+=1;profiles.add(p)
    if ex is None:ex=(p,f2,f3,f6,qmin)
  print('E3',e,'R',R,'before',before,'after',after,'profiles',len(profiles),'min Q cost',best,'example',ex,flush=True)
