from itertools import combinations
from collections import Counter
S=set(range(1,32));planes={frozenset((a,b,a^b)) for a,b in combinations(S,2)}
base={0,1,2,4,8,16};hist=Counter()
for extras in combinations(set(range(32))-base,2):
    B=base|set(extras)
    D={a^b for a,b in combinations(B,2)}
    hist[sum(not p&D for p in planes)]+=1
assert hist=={0:225,2:90,6:10}
print(hist)
