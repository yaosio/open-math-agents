"""Exact/limited search for 16-point PG(4,4) saturating sets with an 8-point hyperplane.
D spans H=PG(3,4), fix four basis dirs then canonical augment under monomial group.
Outside B affine 8-set contains0 by translation. Exact outside coverage forces disjoint
25-point neighborhoods b+U and two remaining points per B-secant; B differences in H-holes.
"""
from itertools import combinations,permutations,product
from collections import Counter
import numpy as np
import argparse,time,pathlib,json,math
from pg4_projective import MUL,INV

DIM=4;V=256;FULL=(1<<V)-1
def mul(x,s):return sum(MUL[(x>>(2*i))&3][s]<<(2*i)for i in range(DIM))
SCL=[[mul(x,s)for x in range(V)]for s in range(4)]
def norm(x):
    if not x:return 0
    i=(x&-x).bit_length()-1
    return SCL[INV[(x>>(i//2*2))&3]][x]
NORM=[norm(x)for x in range(V)]
PTS=sorted(set(NORM)-{0});N=len(PTS);assert N==85
IDX={p:i for i,p in enumerate(PTS)};ALL=(1<<N)-1
I2P=[1<<i for i in range(N)];BASIS=tuple(IDX[1<<(2*i)]for i in range(DIM))
LINE=[[0]*N for _ in range(N)]
for i,j in combinations(range(N),2):
    u,v=PTS[i],PTS[j]
    LINE[i][j]=LINE[j][i]=I2P[i]|I2P[j]|sum(I2P[IDX[NORM[u^SCL[s][v]]]]for s in (1,2,3))
    assert LINE[i][j].bit_count()==5
def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x-=b
def cover(D):
    B=sum(I2P[p]for p in D)
    for i,j in combinations(D,2):B|=LINE[i][j]
    return B
def add(C,D,p):
    U=C|I2P[p]
    for q in D:U|=LINE[p][q]
    return U
def monomial_maps():
    arr=np.empty((648,N),dtype=np.uint8)
    raw=np.array(PTS,dtype=np.uint16);D=np.array([(raw>>(2*i))&3 for i in range(DIM)])
    mt=np.array(MUL,dtype=np.uint16);nt=np.zeros(V,dtype=np.uint8)
    for x in range(1,V):nt[x]=IDX[NORM[x]]
    j=0
    for perm in permutations(range(DIM)):
        for ss in product((1,2,3),repeat=DIM-1):
            scal=(1,)+ss;x=np.zeros(N,dtype=np.uint16)
            for i in range(DIM):x|=mt[D[perm[i]],scal[i]]<<(2*i)
            arr[j]=nt[x];j+=1
    assert j==648
    return arr

def verify(D,B):
    # F4^5 projective dirs H=(d,0), B=(b,1) with coordinate4 outside.
    dirs=[PTS[i]for i in D]+[b|(1<<8)for b in B]
    X={0}
    from pg4_projective import SCL as F5
    for p in dirs:
        for s in (1,2,3):X.add(F5[s][p])
    assert len(X)==49 and {u^v for u in X for v in X}==set(range(1024))
    path=pathlib.Path(__file__).with_name("pg4_i8_witness.json");path.write_text(json.dumps(sorted(X-{0})))
    print("VERIFIED 48-COLUMN WITNESS",path,D,B,flush=True)

class Search:
    def __init__(self,cap,sec):
        self.t0=time.monotonic();self.deadline=self.t0+sec;self.cap=cap
        self.nodes=0;self.bnodes=0;self.count=Counter();self.cuts=Counter();self.holes=Counter();self.maxB=0
    def stop(self):
        return self.nodes+self.bnodes>self.cap or time.monotonic()>self.deadline
    def bsearch(self,D,C):
        holes=ALL^C;m=holes.bit_count();self.holes[m]+=1
        if m>28:self.cuts["H holes>28"]+=1;return None
        if m==0:self.cuts["H holes=0"]+=1;return None
        dirs=list(bits(holes));L=sorted(SCL[s][PTS[i]]for i in dirs for s in (1,2,3))
        allowed=set(L)
        U=[0]+[SCL[s][PTS[i]]for i in D for s in (1,2,3)]
        UB=[sum(1<<(x^u)for u in U)for x in range(V)]
        # precompute clique masks, actual affine candidate values
        adj=[sum(1<<j for j,y in enumerate(L)if x^y in allowed)for x in L]
        def walk(P,occ,B,seen):
            self.bnodes+=1
            if len(B)>self.maxB:self.maxB=len(B)
            if self.bnodes%1000==0 and self.stop():return "time"
            if len(B)==8:
                assert occ.bit_count()==256
                if seen==holes:return B
                self.cuts["H coverage"]+=1;return None
            if P.bit_count()<8-len(B):self.cuts["B clique"]+=1;return None
            if (holes^seen).bit_count()>28-math.comb(len(B),2):self.cuts["H pair budget"]+=1;return None
            while P:
                bit=P&-P;P-=bit;j=bit.bit_length()-1;b=L[j]
                O=UB[b];seen2=seen
                if O&occ:self.cuts["outside neighborhoods"]+=1;continue
                good=True
                for a in B:
                    x=SCL[2][a]^SCL[3][b];y=SCL[3][a]^SCL[2][b]
                    mask=(1<<x)|(1<<y)
                    if x==y or mask&(occ|O):good=False;break
                    O|=mask;seen2|=I2P[IDX[NORM[a^b]]]
                if not good:self.cuts["outside secants"]+=1;continue
                res=walk(P&adj[j],occ|O,B+[b],seen2)
                if res is not None:return res
                if P.bit_count()<8-len(B):break
            return None
        return walk((1<<len(L))-1,UB[0],[0],0)
    def run(self):
        G=monomial_maps()
        def dsearch(D,C,G,last):
            self.nodes+=1;self.count[len(D)]+=1
            if self.nodes%1000==0 and self.stop():return False
            if len(D)==8:
                B=self.bsearch(D,C)
                if B=="time":return False
                if B is not None:verify(D,B);return False
                return True
            for p in range(last+1,N):
                if p in D or G[:,p].min()!=p:continue
                C1=add(C,D,p);t=len(D)+1
                # D8 must cover at least 57 projective points (28 holes).
                if C1.bit_count()+sum(1+3*j for j in range(t,8))<57:
                    self.cuts["D coverage budget"]+=1;continue
                if not dsearch(D+(p,),C1,G[G[:,p]==p],p):return False
            return True
        done=dsearch(BASIS,cover(BASIS),G,-1)
        print("D counts",dict(self.count),"B nodes",self.bnodes,"maxB",self.maxB,"holes",dict(sorted(self.holes.items())),
              "cuts",dict(self.cuts),"seconds",round(time.monotonic()-self.t0,3),"exhausted",done,flush=True)
        if done:print("EXHAUSTED i=8 branch (ordinary deterministic replay), no witness",flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--cap',type=int,default=200000);p.add_argument('--secs',type=float,default=30);a=p.parse_args()
    Search(a.cap,a.secs).run()
