#!/usr/bin/env python3
"""Exploratory LP relaxation on the hard 7-branch topology. Not a certificate."""
import numpy as np
from scipy.optimize import linprog
G=[(1,2),(3,4),(5,6),(2,5),(2,6),(1,3),(1,4)]
n=len(G);N=1<<n;ALL=(1<<N)-1
P=[]
for p in range(N):
    v=0; seen=set(); footprint=0
    while v not in seen:
        seen.add(v); b=p>>v&1;footprint|=1<<(2*v+b);v=G[v][b]
    P.append(footprint)
low=[sum(1<<p for p in range(N) if not p>>j&1) for j in range(n)]
E=[sum(1<<p for p in range(N) if P[p]>>e&1) for e in range(2*n)]
def closure(w,B):
    for j in range(n):
        if B>>j&1:
            w|=((w&low[j])<<(1<<j))|((w&~low[j])>>(1<<j))
    return w
from functools import cache
@cache
def masks(B):
    wset={0}
    for e in range(2*n):
        if not B>>(e//2)&1:wset|={w|E[e] for w in wset}
    mset=set()
    for w in wset:
        win=closure(w,B)
        if win==ALL:continue
        valid=True
        for j in range(n):
            if B>>j&1:
                z=closure(w,B^(1<<j));f=(((z&low[j])<<(1<<j))|((z&~low[j])>>(1<<j)))
                if not(z&~f&low[j]) or not(z&~f&~low[j]):valid=False;break
        if valid and win&~w:mset.add(win&~w)
    res=[]
    for m in sorted(mset,key=lambda x:(-x.bit_count(),-x)):
        if not any(m&q==m for q in res):res.append(m)
    return res

def test(blocks):
    cols=[(i,m) for i,B in enumerate(blocks) for m in masks(B)]
    M=np.zeros((N+len(blocks),len(cols)+1))
    for k,(i,m) in enumerate(cols):
        for p in range(N): M[p,k]=-int(m>>p&1)
        M[N+i,k]=1
    M[:N,-1]=1
    rhs=np.r_[np.zeros(N),np.ones(len(blocks))]
    c=np.zeros(len(cols)+1);c[-1]=-1
    r=linprog(c,A_ub=M,b_ub=rhs,bounds=(0,None),method='highs')
    print(blocks,'sizes',[len(masks(B)) for B in blocks],'uniform max',sum(max(m.bit_count() for m in masks(B)) for B in blocks),'fractional coverage',r.x[-1] if r.success else r.message)
for B in [[1,2,4,24,96],[1,2,4,24,32,64],[1,2,4,72,48],[1,2,4,8,48,64],[1,2,4,72,16,32],[1,2,4,8,16,96],[1,2,4,8,16,32,64]]:test(B)
