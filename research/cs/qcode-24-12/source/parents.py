#!/usr/bin/env python3
"""Reconstruct candidate modified four-circulant parents from Harada 2024 Table 2.
PDF plain text loses the overbar on omega; enumerate both F4 choices and require
exact Hermitian orthogonality. Minimum distance and A8 then independently checked.
"""
import itertools,json
def mul(a,b):
    x=0
    if b&1:x^=a
    if b&2:x^=((a<<1)^ (7 if a&2 else 0))&3
    return x
M=[[mul(a,b) for b in range(4)] for a in range(4)]
sq=[M[a][a] for a in range(4)]
def shiftrow(r,i,mu):
    n=len(r);return [r[(j-i)%n] if j>=i else M[mu][r[(j-i)%n]] for j in range(n)]
def expand(s):
    return itertools.product(*[(2,3) if c=='w' else (int(c),) for c in s])
def gen(a,b,mu):
    A=[shiftrow(a,i,mu) for i in range(6)];B=[shiftrow(b,i,mu) for i in range(6)]
    P=[A[i]+B[i] for i in range(6)]+[[sq[B[j][i]] for j in range(6)]+[sq[A[j][i]] for j in range(6)] for i in range(6)]
    G=[[int(i==j) for j in range(12)]+P[i] for i in range(12)]
    for x in G:
        for y in G:
            z=0
            for u,v in zip(x,y):z^=M[u][sq[v]]
            if z:return None
    return G
patterns=[(1,'101011','www101',513),(1,'1w11w1','w1w101',594),(1,'1ww0w1','w00w00',594),(1,'0110ww','www101',837),(1,'0110ww','111000',837),(1,'1110ww','1w1100',837),(1,'1www1w','www000',837),
(2,'1ww1ww','w00w10',513),(2,'111ww0','w01ww0',513),(2,'1ww1w0','w0ww10',513),(2,'1ww1w0','000w10',513),(2,'111w0w','1ww1ww',513),(2,'1ww11w','wwww10',513),(2,'1ww1w1','00ww10',513),(2,'011www','w01ww0',513),(2,'01ww00','1w01w0',513)]
parents=[]
for i,(mu,a,b,A8) in enumerate(patterns):
    cnt=0
    for x in expand(a):
        for y in expand(b):
            G=gen(x,y,mu)
            if G is None:continue
            cnt+=1;parents.append({'type':i,'mu':mu,'a':x,'b':y,'expected_A8':A8,'rows':G})
    print('table row',i,'orthogonal assignments',cnt)
json.dump(parents,open('qcode24/experiments/parent-candidates.json','w'))
with open('qcode24/experiments/parent-candidates.txt','w') as f:
    for i,p in enumerate(parents):
        print(i,p['type'],p['expected_A8'],file=f)
        for row in p['rows']:print(''.join(map(str,row)),file=f)
