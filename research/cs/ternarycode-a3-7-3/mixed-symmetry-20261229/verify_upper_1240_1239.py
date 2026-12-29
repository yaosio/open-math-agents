"""Independent last small modular checks for upper bounds conditional on exact graph/cubic tables."""
from itertools import product,combinations,combinations_with_replacement
from collections import Counter
# For a nonconstant outgoing b row, at least eight four-support residues are nonzero.
T6=list(combinations(range(6),3));mn=20
for b in product(range(3),repeat=6):
 if len(set(b))==1:continue
 mn=min(mn,20-max(Counter(sum(b[i] for i in t)%3 for t in T6).values()))
assert mn==8
# Every code with upper gap<=246 and Q=0, F7=0, F2+F3>=30 has <=7 nonzero linear 4-residues.
assert (246-60)//24==7
# Enumerate all pair covers of up to five bad supports; all viable are precisely five bad pairs and zero bad triples.
E=list(combinations(range(7),2));T=list(combinations(range(7),3));TM=[tuple(E.index(e) for e in combinations(t,2)) for t in T];mask=[sum(1<<j for j,t in enumerate(T) if e in TM[j]) for e in range(21)]
cc=[]
for v in combinations_with_replacement(range(3),7):
 bad=sum(1<<j for j,t in enumerate(T) if sum(v[i] for i in t)%3!=1)
 for k in range(6):
  for I in combinations(range(21),k):
   m=0
   for i in I:m|=mask[i]
   left=(bad&~m).bit_count()
   if k+left<=5:assert k==5 and left==0;cc.append((v,I))
assert len(cc)==39
# At gap<=246, F2+F3<=123, at most5 bad supports of cost>=21, one nonunit pair per bad support.
# H=1+9b, b a unit, pair Fourier trace correction modulo27 is 9 or18.
assert 246//2//21==5 and 246//2-5*21<21
surv=0
for v,I in cc:
 for d in product((1,2),repeat=5):
  corr=dict(zip(I,d))
  if all((sum(v[i] for i in t)+sum(corr.get(i,0) for i in TM[k]))%3==1 for k,t in enumerate(T)):surv+=1
assert surv==0
print('VERIFIED nonconstant-row and all39 five-pair covers ×32 corrections')
