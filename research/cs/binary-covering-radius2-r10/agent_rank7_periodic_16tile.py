from itertools import combinations
from collections import Counter
def canon(P):return min(tuple(sorted(v^q for v in P))for q in P)
def complements(A):
    D={a^b for a,b in combinations(A,2)}
    good={x:sum(1<<y for y in range(64) if x!=y and x^y not in D)for x in range(64)}
    out=set()
    def rec(T,C):
        if len(T)==8:out.add(canon(T));return
        while C:
            if C.bit_count()<8-len(T):return
            p=C&-C;C^=p;x=p.bit_length()-1
            rec(T+[x],C&good[x])
    rec([0],good[0]);return out
for w,n in [(2,6),(3,6),(4,0),(5,0),(6,30)]:
    A=[0,1,2,4,8,16,32,(1<<w)-1]
    C=complements(A)
    assert len(C)==n
    assert all(len({a^b for a,b in combinations(B,2)})==7 for B in C)
    print(w,n,'linear' if n else 'no complement')
