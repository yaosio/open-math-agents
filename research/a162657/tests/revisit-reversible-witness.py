"""Targeted connectivity test, exact bidirectional paid row steps.
Not a general sufficiency test; timeouts inconclusive."""
from math import gcd
from functools import lru_cache
from sympy import factorint, divisors
from collections import deque
import time,json,sys
@lru_cache(200000)
def fac(n): return tuple((int(p),int(e)) for p,e in factorint(n).items())
def G(p,L): return (p**L-1)//(p-1)
def state(m,n):
    rows=fac(m);s=1
    for p,e in rows:s*=G(p,e+1)
    assert n*s%m==0
    return n*s//m,rows
def neighbors(Z,rows):
    R=dict(rows);A=dict(fac(Z))
    for p in set(A)|set(R):
        e=R.get(p,0);L=e+1;gOld=G(p,L)
        g=next(int(d) for d in divisors(L) if Z*G(p,int(d))%gOld==0)
        for delta in (g,-g):
            if delta>0:
                if A.get(p,0)<g:continue
                W=Z*G(p,L+g)//(p**g*gOld)
                assert Z*G(p,L+g)==W*p**g*gOld and W>Z
            else:
                if L<=g:continue
                W=Z*p**g*G(p,L-g)//gOld
                assert Z*p**g*G(p,L-g)==W*gOld and W<Z
            Q=R.copy()
            if e+delta:Q[p]=e+delta
            else:del Q[p]
            yield (W,tuple(sorted(Q.items()))),(p,delta)
def test(n,m,sec):
    start=(n,());goal=state(m,n)
    A={start:None};B={goal:None};qa=deque([start]);qb=deque([goal]);t=time.monotonic()
    def path(d,x):
        a=[]
        while d[x] is not None:
            prior,move=d[x];a.append((x,move));x=prior
        return a
    while qa and qb:
        if time.monotonic()-t>sec:return dict(n=n,m=m,status='timeout',statesA=len(A),statesB=len(B))
        a,b,Q=(A,B,qa) if len(qa)<=len(qb) else (B,A,qb)
        x=Q.popleft()
        for y,step in neighbors(*x):
            assert y[0]<=4*n*n, (n,y)
            if y in a:continue
            a[y]=(x,step);Q.append(y)
            if y in b:
                pa=path(A,y);pb=path(B,y)
                moves=[move for _,move in reversed(pa)]+[(p,-d) for _,(p,d) in pb]
                R={};Z=n
                for p,d in moves:
                    e=R.get(p,0);G0=G(p,e+1);G1=G(p,e+1+d)
                    num=Z*G1*p**max(0,-d);den=G0*p**max(0,d)
                    assert num%den==0
                    W=num//den
                    R[p]=e+d
                    if not R[p]:del R[p]
                    Z=W
                assert (Z,tuple(sorted(R.items())))==goal
                return dict(n=n,m=m,status='connected',statesA=len(A),statesB=len(B),moves=moves,reverse=sum(d<0 for _,d in moves))
    return dict(n=n,m=m,status='disconnected',statesA=len(A),statesB=len(B))
if __name__=='__main__':
    for n,m in [(96,2**8*3*73),(108,2**4*3**4*11),(210,210),(1,6),(1,28),(1,120),(1,672)]:
        print(json.dumps(test(n,m,20)),flush=True)
