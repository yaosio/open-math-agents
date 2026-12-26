"""i=8 outside exact cover, inverted search by XOR-zero B shapes.
B8 contains0 and XOR-sum0, F2 rank d=3..6, exactly one matroid shape per d.
Normalize first F4 independent pivots among fixed F2 generators.
"""
from itertools import combinations,product
from collections import Counter
import argparse,time,math
from pg4_i8 import PTS,NORM,IDX,SCL,ALL,I2P,FULL,cover,verify,bits

def gen_generators(d,r):
    """All F2-independent d-tuples up to GL(4,4) normalizing first independent F4 pivots."""
    for piv in combinations(range(d),r):
        if piv[0]!=0:continue # first generator nonzero
        pivset=set(piv);L=[]
        def walk(i,j,span):
            if i==d:
                yield tuple(L);return
            if i in pivset:
                x=1<<(2*j);assert x not in span
                L.append(x);yield from walk(i+1,j+1,span|{s^x for s in span});L.pop()
            else:
                for x in range(1,1<<(2*j)):
                    if x in span:continue
                    L.append(x);yield from walk(i+1,j,span|{s^x for s in span});L.pop()
        yield from walk(0,0,{0})

def shape(g):
    d=len(g)
    if d==3:return sorted({g[0]*0 ^ g[0]*(b&1) ^ g[1]*((b>>1)&1) ^ g[2]*((b>>2)&1) for b in range(8)})
    if d==4:
        a,*bs=g
        return sorted([0,a]+[x for b in bs for x in (b,a^b)])
    if d==5:
        a,b,c,d,e=g
        return sorted([0,a,b,a^b,c,d,e,c^d^e])
    if d==6:
        x=0
        for a in g:x^=a
        return sorted([0,*g,x])
    assert False

class Search:
    def __init__(self,cap,sec):
        self.cap=cap;self.deadline=time.monotonic()+sec;self.n=0;self.seen=set();self.cuts=Counter();self.covernodes=0
        self.t0=time.monotonic()
    def stop(self):return self.n>self.cap or time.monotonic()>self.deadline
    def tryB(self,B,d,r):
        self.n+=1
        if len(set(B))!=8:raise AssertionError
        if tuple(B)in self.seen:self.cuts["duplicate B"]+=1;return False
        self.seen.add(tuple(B));self.cuts["unique B"]+=1
        E=sum(1<<b for b in B);H=0
        for a,b in combinations(B,2):
            H|=I2P[IDX[NORM[a^b]]]
            x=SCL[2][a]^SCL[3][b];y=SCL[3][a]^SCL[2][b]
            M=(1<<x)|(1<<y)
            if M&E:self.cuts["B secant collision"]+=1;return False
            E|=M
        assert E.bit_count()==64
        rem=FULL^E
        masks=[];dirs=[];union=0;inc=[[]for _ in range(256)]
        for i,p in enumerate(PTS):
            if H>>i&1:continue
            X=0;ok=True
            for s in (1,2,3):
                q=SCL[s][p]
                Z=sum(1<<(b^q)for b in B)
                if Z&(E|X):ok=False;break
                X|=Z
            if not ok:continue
            assert X.bit_count()==24
            j=len(masks);masks.append(X);dirs.append(i);union|=X
            for x in bits(X):inc[x].append(j)
        if len(masks)<8 or union!=rem:self.cuts["outside no cover candidates"]+=1;return False
        self.cuts["outside candidate full"]+=1
        def rec(R,D,C):
            self.covernodes+=1
            if self.covernodes%1000==0 and self.stop():return "time"
            if not R:
                assert len(D)==8
                if C|H==ALL:
                    verify(D,B);return "found"
                self.cuts["inside uncovered"]+=1;return None
            best=None
            for x in bits(R):
                I=[j for j in inc[x]if masks[j]&R==masks[j]]
                if not I:return None
                if best is None or len(I)<len(best):
                    best=I
                    if len(best)==1:break
            for j in best:
                i=dirs[j];C1=C|I2P[i]
                # need enough future projective coverage; each added direction contributes at most 1+3t.
                for q in D:
                    from pg4_i8 import LINE
                    C1|=LINE[i][q]
                t=len(D)+1
                if (C1|H).bit_count()+sum(1+3*z for z in range(t,8))<85:continue
                z=rec(R^masks[j],D+[i],C1)
                if z:return z
            return None
        z=rec(rem,[],0)
        if z=="found":return True
        return False
    def run(self,ds,rs):
        for d in ds:
            for r in rs:
                if not (math.ceil(d/2)<=r<=min(d,4)):continue
                before=self.n;t=time.monotonic()
                for g in gen_generators(d,r):
                    if self.n%1000==0 and self.stop():
                        print("STOP d,r",d,r,"n",self.n,"covernodes",self.covernodes,"cuts",dict(self.cuts),"sec",round(time.monotonic()-self.t0,3),flush=True);return
                    if self.tryB(shape(g),d,r):return
                print("EXHAUSTED d,r",d,r,"generated",self.n-before,"cuts",dict(self.cuts),"sec",round(time.monotonic()-t,3),flush=True)
        print("DONE n",self.n,"covernodes",self.covernodes,"cuts",dict(self.cuts),"sec",round(time.monotonic()-self.t0,3),flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--d',type=int,nargs='+',default=[3,4,5,6]);p.add_argument('--r',type=int,nargs='+',default=[2,3,4]);p.add_argument('--cap',type=int,default=100000);p.add_argument('--secs',type=float,default=30)
    a=p.parse_args();Search(a.cap,a.secs).run(a.d,a.r)
