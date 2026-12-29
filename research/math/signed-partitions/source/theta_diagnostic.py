"""Bounded diagnostic only, not an unrestricted Newman search.
Theta-chain family: product over odd a of (1+s_a x^a) and at most
one optional theta4((s_a x^a)^m_a), m_a>=1, per a.
Search weight-ordered, exact coefficient pruning; stop on first witness
or fixed node budget. Future choices at weights>n cannot affect n.
"""
from itertools import combinations
from math import isqrt
import sys
N=int(sys.argv[1]) if len(sys.argv)>1 else 24
CAP=int(sys.argv[2]) if len(sys.argv)>2 else 50000
nodes=0
deep=0
counts=[0]*(N+1)
witness=None
def mul_sparse(c, terms):
    o=c[:]
    for j,v in terms:
        for k in range(j,N+1):o[k]+=v*c[k-j]
    return o

def search(n,c,signs,used,flips):
    global nodes,deep,witness
    nodes+=1
    if nodes>CAP: raise RuntimeError("cap")
    deep=max(deep,n-1);counts[n-1]+=1
    if n>N:
        witness=(signs.copy(),flips.copy(),c);return True
    for s in (1,-1) if n%2 else (0,):
        if s:
            signs[n]=s
            base=mul_sparse(c,[(n,s)])
        else:base=c
        choices=[a for a in signs if n%a==0 and a not in used]
        plus=[a for a in choices if -2*signs[a]**(n//a)==2]
        minus=[a for a in choices if -2*signs[a]**(n//a)==-2]
        # For even n only negative starts; parity makes at most two targets.
        for ip in range(len(plus)+1):
            for im in range(len(minus)+1):
                if abs(base[n]+2*(ip-im))>1:continue
                for P in combinations(plus,ip):
                    for M in combinations(minus,im):
                        b=base
                        sel=P+M
                        for a in sel:
                            phase=signs[a]**(n//a)
                            terms=[(n*j*j,2*(-1)**j*phase**(j*j)) for j in range(1,isqrt(N//n)+1)]
                            b=mul_sparse(b,terms)
                            used.add(a);flips[a]=n//a
                        if search(n+1,b,signs,used,flips):return True
                        for a in sel:used.remove(a);flips.pop(a)
        if s:signs.pop(n)
    return False
try:
    print("witness" if search(1,[1]+[0]*N,{},set(),{}) else "excluded",flush=True)
except RuntimeError:print("capped")
print("N",N,"nodes",nodes,"deep",deep,"counts",counts)
if witness:print(witness)
