"""Exact finite Sylver solver with certified strategy-stealing shortcuts.

A state is its gap bitmask (ordinary numerical semigroup). Zero means P;
positive integer means N with an explicit winning move; negative integer
-t means N by the exact comparable-move theorem with t as its witness.
The theorem is separately kernel-checked in QuietEnd.lean.
"""
from functools import lru_cache
from math import gcd
from time import monotonic
import sys,json
from prune40 import apery,minimal,frob

class Limit(Exception):pass
def gaps_mask(G):
    F=frob(G)
    assert F is not None
    if F<0:return 0
    m=min(G);D=apery(G)
    return sum(1<<x for x in range(1,F+1) if x<D[x%m])

def moves(G):
    G&=~3
    while G:
        l=G&-G;yield l.bit_length()-1;G^=l

def add(G,m):
    full=(1<<G.bit_length())-1
    a=full^G;s=m
    while s<G.bit_length():
        a|=(a<<s)&full;s*=2
    return full^a

def comparable(G,t):
    # every safe reply surviving the move t must eliminate t.
    C=add(G,t)
    if C.bit_length()-1>t:return False
    for u in moves(C):
        if add(G,u)>>t&1:return False
    return True

def ender_oracle(G,extended):
    F=G.bit_length()-1
    if F<=1:return 0
    # Minimal possible genus for a given Frobenius number. By complement
    # pairing, all distinct pairs of gaps summing to F are impossible.
    if G.bit_count()==F//2+1:return -F
    if extended:
        # Test small candidates only when they eliminate every greater gap.
        tested=0
        for t in moves(G):
            if t==F:break
            if comparable(G,t):return -t
            tested+=1
            if tested>=3:break
    return None

class Solver:
    def __init__(self,mode='base',cap=500000):
        self.mode=mode;self.cap=cap;self.memo={};self.calls=0;self.shortcuts=0
        self.edges=0;self.paired=0;self.cache_wins=0
    def solve(self,G):
        if G in self.memo:return self.memo[G]
        if len(self.memo)>=self.cap:raise Limit()
        self.calls+=1
        if self.mode not in ('base','cache_first','cache_small'):
            v=ender_oracle(G,self.mode in ('comparable','comparable_witness'))
            if v is not None:
                if v<0:
                    self.shortcuts+=1
                    if self.mode.endswith('_witness'):
                        t=-v
                        r=self.solve(add(G,t))
                        assert r>=0
                        v=t if r==0 else r
                        assert self.memo.get(add(G,v))==0
                self.memo[G]=v;return v
        pairs=0
        if self.mode in ('cache_first','cache_small'):
            unknown=[]
            for m in moves(G):
                C=add(G,m)
                v=self.memo.get(C)
                if v==0:
                    self.cache_wins+=1;self.memo[G]=m;return m
                if v is None:unknown.append((m,C))
                elif v>0:pairs|=1<<v
            if self.mode=='cache_small':unknown.sort(key=lambda x:(x[1].bit_count(),x[0]))
            for m,C in unknown:
                if pairs>>m&1:self.paired+=1;continue
                self.edges+=1
                v=self.solve(C)
                if v==0:self.memo[G]=m;return m
                if v>0:pairs|=1<<v
            self.memo[G]=0;return 0
        for m in moves(G):
            if pairs>>m&1:
                self.paired+=1;continue
            self.edges+=1
            v=self.solve(add(G,m))
            if v==0:
                self.memo[G]=m;return m
            if v>m:pairs|=1<<v
        self.memo[G]=0;return 0
    def verify(self):
        # Independent direct eligibility checks of each proof state.
        # P children skipped via pair symmetry can be certified by adding a
        # move from the parent whose known response is that skipped move.
        for G,v in self.memo.items():
            if v<0:
                assert G>>(-v)&1 and -v>1 and comparable(G,-v)
            elif v>0:
                assert G>>v&1 and v>1 and self.memo.get(add(G,v))==0
            else:
                answers={}
                for m in moves(G):
                    C=add(G,m)
                    if C in self.memo:
                        r=self.memo[C];assert r!=0
                        if r>0:answers[r]=m
                for m in moves(G):
                    C=add(G,m)
                    if C not in self.memo:
                        assert m in answers
                        t=answers[m]
                        assert C>>t&1 and self.memo.get(add(C,t))==0
        return len(self.memo)
    def run(self,gens):
        S=gaps_mask(minimal(tuple(gens)));t=monotonic();value=None
        try:value=self.solve(S)
        except Limit:pass
        sec=monotonic()-t
        # Under a stopped root, all stored entries remain exact, but
        # a P memo entry's skipped child might have been overwritten? Never.
        vt=monotonic();n=self.verify();vsec=monotonic()-vt
        return {'generators':list(gens),'mode':self.mode,'outcome':None if value is None else ('P' if value==0 else 'N'),'value':value,'states':n,'calls':self.calls,'shortcuts':self.shortcuts,'paired_skips':self.paired,'cache_wins':self.cache_wins,'edges':self.edges,'seconds':round(sec,6),'verify_seconds':round(vsec,6)}
if __name__=='__main__':
    mode=sys.argv[1];cap=int(sys.argv[2]);G=tuple(map(int,sys.argv[3:]));print(json.dumps(Solver(mode,cap).run(G)))
