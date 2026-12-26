"""C5 automorphism with two fixed deficit points and five 5-cycles.
Enumerate only orbit incidence matrices (not unrestricted blocks).
Two whole-cycle fixed blocks, 6 nonfixed orbits; 2 star rows sum4,
4 ordinary rows sum5. Cross-cycle pairs contribute distinct mod5 shifts.
"""
from itertools import product,combinations
from collections import Counter
PAIRS=list(combinations(range(5),2))
ROW={t:[a for a in product(range(2),range(2),range(3),range(3),range(3))if sum(a)==t and (t!=4 or max(a)<=1)]for t in (4,5)}
T=(5,5,6,6,6)
def matrices():
    def rec(A,s,p,d):
        j=len(A)
        if j==6:
            assert s==T;yield tuple(A);return
        t=4 if j<2 else 5
        for a in ROW[t]:
            if j==1 and a<A[-1]:continue
            if j>=3 and a<A[-1]:continue
            S=tuple(x+y for x,y in zip(s,a));P=tuple(x+a[i]*a[h]for x,(i,h)in zip(p,PAIRS));D=tuple(x+int(a[i]==2)for i,x in zip(range(2,5),d))
            if any(x>y for x,y in zip(S,T))or max(P)>5 or max(D)>2:continue
            if any(S[i]+(5-j)*(1 if i<2 else 2)<T[i]for i in range(5)):continue
            yield from rec(A+[a],S,P,D)
    yield from rec([], (0,)*5,(0,)*10,(0,)*3)
if __name__=='__main__':
    L=list(matrices());print('rows',len(ROW[4]),len(ROW[5]),'matrices',len(L))
    print('cross usage histogram',Counter(sum(sum(a[i]*a[j]for i,j in PAIRS)for a in A)for A in L))
    print('first',L[:10])
