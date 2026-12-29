#!/usr/bin/env python3
"""Exact word-parallel component graph, with optional early oversized witness.
Each normalized complementary pair uses two affine forms in (x,y). For fixed
x these are cyclic rotations of pre-dilated integer bit masks of A and B.
"""
from random import Random
from time import perf_counter
from components import comps,brute_edges

class Graph:
    def __init__(self,p,A,B):
        self.p=p;self.mask=(1<<p)-1
        a=set(A);b=set(B);assert a.isdisjoint(b)
        self.E=self.mask^sum(1<<x for x in a|b)
        inv2=pow(2,-1,p);inv3=pow(3,-1,p)
        self.coeffs=[(2,3),(-1,-2),(-1,2),(inv2,3*inv2),(inv2,-inv2),(inv3,2*inv3)]
        self.coeffs=[(x%p,y%p) for x,y in self.coeffs]
        self.dilate={};self.shifts={}
        for beta in {q for pair in self.coeffs for q in pair}:
            iv=pow(beta,-1,p)
            self.dilate[beta]=(sum(1<<((iv*x)%p) for x in a),sum(1<<((iv*x)%p) for x in b))
            self.shifts[beta]=(iv-1)%p
    def rot(self,m,s):
        return (m>>s)|((m<< (self.p-s))&self.mask) if s else m
    def neigh(self,x):
        r={}
        for b,(a,m) in self.dilate.items():
            s=(self.shifts[b]*x)%self.p;r[b]=(self.rot(a,s),self.rot(m,s))
        ans=0
        for a,b in self.coeffs:
            aa,ab=r[a];ba,bb=r[b];ans|=(aa&bb)|(ab&ba)
        return ans&self.E&~(1<<x)
    def components(self,limit=None):
        remaining=self.E;out=[];rows=0
        while remaining:
            Q=remaining&-remaining;remaining^=Q;size=1
            while Q:
                w=Q&-Q;Q^=w;x=w.bit_length()-1
                new=self.neigh(x)&remaining;rows+=1
                remaining^=new;Q|=new;size+=new.bit_count()
                if limit is not None and size>limit:return size,rows
            out.append(size)
        return sorted(out,reverse=True),rows
    def edge_count(self):
        r=self.E;s=0
        while r:
            w=r&-r;r^=w;s+=self.neigh(w.bit_length()-1).bit_count()
        assert s%2==0;return s//2

def check():
    rng=Random(20261229)
    for p in (5,7,11,13,17,19,23,29):
        for _ in range(16):
            L=list(range(p));rng.shuffle(L);q=p//4;A=set(L[:q]);B=set(L[q:2*q]);g=Graph(p,A,B)
            E=brute_edges(p,A,B)
            got={(x,y) for x in range(p) if (g.E>>x)&1 for y in range(x+1,p) if (g.neigh(x)>>y)&1}
            assert got==E
            assert g.components()[0]==list(map(len,comps(p,A,B)))
    print('128 exact graph controls match independent direct AP enumeration.')

def bench():
    rng=Random(20261229)
    for p in (251,1009,5003,10007):
        L=list(range(p));rng.shuffle(L);q=p//4;A=set(L[:q]);B=set(L[q:2*q]);t=perf_counter();r1=list(map(len,comps(p,A,B)));old=perf_counter()-t
        t=perf_counter();g=Graph(p,A,B);r2,rows=g.components();new=perf_counter()-t
        assert r1==r2
        t=perf_counter();g=Graph(p,A,B);w,n=g.components(q+1);early=perf_counter()-t
        assert isinstance(w,int) and w>q+1
        print(f'p={p} same full components={r1} direct={old:.6f}s bitset={new:.6f}s ratio={old/new:.2f} visited={rows}; certified giant={w} after {n} queried rows, {early:.6f}s',flush=True)
if __name__=='__main__':check();bench()
