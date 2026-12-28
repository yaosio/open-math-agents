"""Exact finite-state characterization for binary polynomial generators.

Polynomials are bit masks, least-significant bit is the constant coefficient.
Input first nonzero bit is 1. Dijkstra on reversed state graph finds the
minimum cost to return to state zero; all edges are nonnegative.
"""
from heapq import heappush, heappop
from collections import defaultdict
import json

def multiply(a,b):
    p=0
    while b:
        bit=b & -b
        p ^= a << (bit.bit_length()-1)
        b ^= bit
    return p

def free_distance(gs):
    if not gs or min(gs)<0: raise ValueError
    d=max(g.bit_length()-1 for g in gs)
    d=max(0,d)
    N=1<<d
    M=N-1
    def transition(s,u):
        x=(s<<1)|u
        return x&M, sum((x&g).bit_count()&1 for g in gs)
    pred=[[] for _ in range(N)]
    for s in range(N):
        for u in (0,1):
            t,w=transition(s,u)
            pred[t].append((s,w,u))
    D=[float('inf')]*N
    D[0]=0
    q=[(0,0)]
    route={}
    while q:
        dist,t=heappop(q)
        if D[t]!=dist: continue
        for s,w,u in pred[t]:
            if dist+w<D[s]:
                D[s]=dist+w
                route[s]=(t,u)
                heappush(q,(D[s],s))
    s,c=transition(0,1)
    weight=c+D[s]
    mask=1
    i=1
    while s:
        s,u=route[s]
        mask |= u<<i
        i+=1
        assert i<=N+1
    # Independent direct polynomial multiplication witness and all-edge lower certificate.
    assert sum(multiply(g,mask).bit_count() for g in gs)==weight
    assert D[0]==0
    for s in range(N):
        for u in (0,1):
            t,w=transition(s,u)
            assert D[s]<=w+D[t]
    return dict(generators=gs,degree=d,states=N,weight_one=sum(g.bit_count() for g in gs),
                minimum=weight,minimizer=mask,good=weight==sum(g.bit_count() for g in gs),
                potential=D)

if __name__=='__main__':
    for gs in [(5,7),(0o133,0o171,0o145),(0b1001111,0b1011111)]:
        print(json.dumps(free_distance(gs)))
