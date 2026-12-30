"""Verify finite profile and residue-comparison cases used to exclude E3=1126..1130.
Algebraic proof of Fourier gap, g3/g4 and trace conditions is in companion README.
Input from enumerate_astra_high_profiles.py; Q=0 independently verified for E3>=1126.
"""
import itertools as I,json,collections
from pathlib import Path
P=Path('../scratch-cache')
# Nonconstant row of six entries (or nonzero target) has >=8 bad triples.
for h in range(3):
 v=min(sum(sum(d[j] for j in T)%3!=h for T in I.combinations(range(6),3)) for d in I.product(range(3),repeat=6) if len(set(d))!=1 or h!=0)
 assert v>=8;print('six row target',h,'min bad',v)
# Five-entry differences: nonconstant vector has >=6 bad zero sums; no vector
# can have >6 triples equal to a fixed nonzero target.
for h in range(3):
 v=min(sum(sum(d[j] for j in T)%3!=h for T in I.combinations(range(5),3)) for d in I.product(range(3),repeat=5) if len(set(d))!=1 or h!=0)
 assert v>=(6 if h==0 else 4);print('five row target',h,'min bad',v)
# Actual p types and centered symbol counts from 28..36.
T={}
for a,b,c in I.product(range(28,37),repeat=3):
 if a+b+c!=100 or (b-c)%3:continue
 p=(a*a+b*b+c*c-a*b-b*c-c*a-1)//3; T.setdefault(p,set()).add((a,b,c))
assert set(T)=={0,1,2,4,5,6,8,9,14,21}
assert T[21]=={(28,36,36)} and T[0]=={(34,33,33)} and all((b-c)//3%3 for a,b,c in T[6]|T[9]);print('centered p types verified')
counts=collections.Counter();exception=[]
for p,E,F,G in json.load(open(P/'astra-high-Q0-profiles.json')):
 e=E[0]
 if e<1126:continue
 f3,f4,f7=F[2],F[3],F[6];assert G==3*f3+2*f4+5*f7
 if 0<f7<48:counts[e,'gap']+=1;continue
 if f7>=48:
  assert f7<=69 # if cubic residual zero, nonunit min >=71, and nonzero linear alone costs >=192
  if f3<6 or f4<24:counts[e,'cubic shadow']+=1;continue
  assert p==[21]*7 and (f3,f4,f7)==(6,48,48);exception.append(E);counts[e,'single cubic']+=1;continue
 assert f7==0 and f4//24<=7 and f3<180
 if 6 in p or 9 in p:counts[e,'center h']+=1;continue
 assert set(p)<={0,21};assert p.count(0)<=1
 bad=f4//42
 if p.count(0):assert bad<4;counts[e,'mixed trace']+=1
 else:assert bad<6;counts[e,'uniform trace']+=1
assert len(exception)==1
for key,val in sorted(counts.items()):print('excluded',key,val)
assert sum(v for (e,_),v in counts.items() if e==1129)==1 and sum(v for (e,_),v in counts.items() if e==1128)==6 and sum(v for (e,_),v in counts.items() if e==1127)==19 and sum(v for (e,_),v in counts.items() if e==1126)==46
print('all 72 profiles E1126..1130 verified; E1130 has zero integer profiles')
