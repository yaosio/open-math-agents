"""Evaluate published CS predictor on independently bounded large states.
No predictions are treated as proofs; small biased interval sample.
"""
import json,math,statistics,collections
from projection_bound import below,bits,static
from itertools import combinations
A=json.load(open('large-intervals.json'));stats=collections.defaultdict(list)
def count(P,k):
 B=below(P);full=(1<<len(P))-1;C=0
 for L in combinations(range(len(P)),k-1):
  m=sum(1<<x for x in L)
  if any(B[x]&~m for x in L):continue
  R=full^m;C+=sum(not(B[e]&R) for e in bits(R))
 return C
for P,k,lo,hi in A:
 P=tuple(P);n=len(P);cc=count(P,k);pred=-1.076454-0.081455*n+1.780707*math.log2(cc)
 stats[n].append((pred,lo,hi,k))
for n,R in sorted(stats.items()):
 E=[pred-lo for pred,lo,hi,k in R if lo==hi]
 print(n,'intervals',len(R),'inside',sum(lo<=pred<=hi for pred,lo,hi,k in R),
  'below',sum(pred<lo for pred,lo,hi,k in R),'above',sum(pred>hi for pred,lo,hi,k in R),
  'exact sample',len(E),'mean predicted-minus-actual',round(statistics.mean(E),3) if E else None,
  'mae',round(statistics.mean(map(abs,E)),3) if E else None)
