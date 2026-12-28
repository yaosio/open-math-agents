#!/usr/bin/env python3
import json,sys
p,sc=map(int,open(sys.argv[1]).read().splitlines()[0].split())
A=list(map(int,open(sys.argv[1]).read().splitlines()[1].split()))
G=json.load(open('qcode24/experiments/parent-candidates.json'))[p]['rows']
def mul(a,b):
    return (a if b&1 else 0)^(((a<<1)^(7 if a&2 else 0))&3 if b&2 else 0)
def add(x,y):return [a^b for a,b in zip(x,y)]
def scale(x,a):return [mul(a,b) for b in x]
if len(A)==6:
    S=[]
    for i,r in enumerate(A):
        g=G[i][:]
        for j in range(6):
            a=(r>>(2*j))&3
            g=add(g,scale(G[j+6],mul(a,a)))
        S+=[g,scale(g,2)]
else:
    assert len(A)==12
    base=[]
    for g in G:base += [scale(g,2),g]
    S=[]
    for i,r in enumerate(A):
        g=base[i][:]
        for j in range(12):
            if r>>j&1:g=add(g,base[12+j])
        S.append(g)
def word(x):return sum((a&1)<<i or 0 for i,a in enumerate(x)) | sum(((a>>1)&1)<<(24+i) for i,a in enumerate(x))
for s in S:print(hex(word(s))[2:])
