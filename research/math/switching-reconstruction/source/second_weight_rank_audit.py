#!/usr/bin/env python3
"""Independent exact rank check for second RM weight residual blocks.
Enumerate GL(4,2) bases then deduplicate shift groups, rather than subsets.
Ranks lower-bounded over the prime field F_101, matching upper bounds by
explicit ±1 normal vectors. No floating point or reliance on SciPy.
"""
from itertools import product
from collections import Counter
from functools import reduce
from operator import xor

T={1,2,3,4,8,12}
X=lambda xs:reduce(xor,xs,0)

def bases():
    def rec(v,span):
        if len(v)==4:
            yield v; return
        for a in range(1,16):
            if a not in span: yield from rec(v+(a,),span|{s^a for s in span})
    yield from rec((),{0})

def annihilates(q):
    a=0
    for i in q:
        for t in T:a^=1<<(t^i)
    return not a

def rank(A,p=101):
    a=[list(r) for r in A]; h=0
    for c in range(len(a[0])):
        k=next((i for i in range(h,len(a)) if a[i][c]%p),None)
        if k is None:continue
        a[h],a[k]=a[k],a[h]; u=pow(a[h][c]%p,-1,p); a[h]=[v*u%p for v in a[h]]
        for i in range(h+1,len(a)):
            fa=a[i][c];a[i]=[(v-fa*w)%p for v,w in zip(a[i],a[h])]
        h+=1
        if h==len(a):break
    return h

def null_signs(A,ids):
    return [p for p in product((-1,1),repeat=len(ids)) if p[0]==1 and all(sum(p[j]*x[i] for j,i in enumerate(ids))==0 for x in A)]

def support(Q,tr,blocks):
    out=[]
    for z in product((1,-1),repeat=len(Q)):
        if any(sum(z[i]<0 for i in block)%2 for block in blocks):continue
        if (X(q for q,x in zip(Q,z) if x<0)^tr) in T:out.append(z)
    return out

def main():
    six=set(); eight=set(); nb=0
    for a,b,c,d in bases():
        nb+=1
        q=tuple(sorted((0,a,b,c,d,a^b^c^d)))
        if annihilates(q):six.add(q)
        p1=tuple(sorted((0,a,b,a^b)));p2=tuple(sorted((0,c,d,c^d)))
        if annihilates(p1) and annihilates(p2):eight.add(tuple(sorted((p1,p2))))
    print('GL4 bases',nb,'six shift sets',len(six),'double-plane pairs',len(eight)); assert nb==20160
    h=Counter()
    for Q in six:
        for tr in range(16):
            S=support(Q,tr,[range(6)]);assert len(S)==12
            r=rank(S);h[r]+=1
            if r==5: assert len(null_signs(S,range(6)))==1
            else: assert r==6
    print('six exact ranks:',sorted(h.items()));assert h==Counter({5:1440,6:96})
    h=Counter()
    for P,Q in eight:
        for tr in range(16):
            S=support(P+Q,tr,[range(4),range(4,8)]);assert len(S)==24
            r=rank(S);h[r]+=1
            assert r==6 and len(null_signs(S,range(4)))==1 and len(null_signs(S,range(4,8)))==1
    print('two four exact ranks:',sorted(h.items()));assert h==Counter({6:960})
if __name__=='__main__':main()
