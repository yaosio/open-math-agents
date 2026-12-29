"""Brouwer et al. 1998 Lemma5.2(iii) gives unique optimal zero-sum length6 d3 code of size33 up to coordinate permutation and zero-sum translation. Normalize an outside word to zero, H=sum1. No optimal size33 code in H is d>=3 from zero."""
from itertools import product,permutations,combinations
from collections import Counter
C={(a,)*6 for a in range(3)}
for a,b,c in permutations(range(3)):
 p=(a,b,c,c,b)
 for j in range(5):C.add((a,)+p[j:]+p[:j])
d=lambda a,b:sum(x!=y for x,y in zip(a,b));assert len(C)==33 and all(sum(x)%3==0 for x in C) and min(d(a,b) for a,b in combinations(C,2))>=3
T=[w for w in product(range(3),repeat=6) if sum(w)%3==1];H=Counter()
for t in T:
 weights=[sum((a+b)%3!=0 for a,b in zip(w,t)) for w in C];H[(weights.count(1),weights.count(2))]+=1
 assert min(weights)<3
print('all',len(T),'translations obstructed','low-weight histogram',H)
