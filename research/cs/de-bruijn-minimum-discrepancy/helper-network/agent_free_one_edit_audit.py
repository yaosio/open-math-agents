"""Independent exact checks for one-edit isolated-word DFA.
1. Brute mark every free word and its one-substitution neighbors.
2. Audit DAG loop multiplicities and verify K6 rational identity from
   a path-denominator/numerator bound and a finite coefficient prefix,
   without using free_one_edit_generating.py's polynomial operations.
"""
from itertools import product
from functools import lru_cache
from collections import Counter
from free_one_edit_dfa import DFA

def free_direct(w,k):
    S=set(w)
    for a in range(k):
        if a in S:continue
        pred=(a-1)%k;succ=(a+1)%k
        if pred not in S or succ not in S:return False
        if w.index(pred)>=len(w)-1-w[::-1].index(succ):return False
    return True

def brute(k,n):
    repair=bytearray(k**n);weights=[k**(n-1-i)for i in range(n)]
    for w in product(range(k),repeat=n):
        if not free_direct(w,k):continue
        j=sum(a*b for a,b in zip(w,weights));repair[j]=1
        for x,a in enumerate(w):
            for b in range(k):
                if b!=a:repair[j+(b-a)*weights[x]]=1
    return len(repair)-sum(repair)

def dag_bound(E,k):
    active=set()
    @lru_cache(None)
    def f(i):
        assert i!=1
        assert i not in active,('non-loop cycle',i)
        active.add(i)
        C=Counter(E[i]);l=C.pop(i,0);C.pop(1,None)
        assert l<=max(0,k-4),(i,l)
        children=[f(j)for j in C]
        e=[max((c[0][a]for c in children),default=0)for a in range(k)]
        if l:e[l-1]+=1
        d=max((1+c[1]for c in children),default=0)
        active.remove(i)
        return tuple(e),d
    e,d=f(0)
    return e,d,d+sum(e)

def test():
    for k in range(2,9):
        d=DFA(k);E=d.build();N=6 if k==6 else 5
        C=d.count(E,N);B=[brute(k,n)for n in range(1,N+1)]
        assert C==B,(k,C,B)
        print('brute exact',k,N,C,flush=True)
        e,p,D=dag_bound(E,k);print('DAG',k,'path factor exponents',e,'max nonself steps',p,'numerator bound',D,flush=True)
        if k==6:
            # Target F=1−3t−12t²+36t³+72t⁴+(9t−6t²)/(1−2t)^3.
            # Dtop contains (1−2t)^3; target numerator over that common
            # denominator has degree at most 7+sum(e)−3.
            assert e[1]>=3
            deg=max(D,7+sum(e)-3)
            expected=[6,36,216,648]+[3*n*(n+2)*2**(n-1)for n in range(5,deg+1)]
            assert d.count(E,deg)==expected
            print('K6 independent rational identity: coefficients 0..',deg,'suffice',flush=True)
if __name__=='__main__':test()
