from odd_pair_parity import *
import json,collections,itertools
A=list(json.load(open('a50-order3-seven-holes.json')));F=sum(1<<x for x in A);C=collections.Counter(x^y for i,x in enumerate(A) for y in A[:i]);Q=q(F);high=sorted(x for x,m in C.items() if m==5)
count=0
for b in itertools.combinations(high,4):
 if any(C[x^y]!=5 for i,x in enumerate(b) for y in b[:i]):continue
 g=(0,)+b;v=F
 for x in b:v^=shift(F,x)
 assert q(v)==Q
 print('potential 5-term',g,'weight',v.bit_count())
 count+=1
print('complete 5-term candidates',count)
