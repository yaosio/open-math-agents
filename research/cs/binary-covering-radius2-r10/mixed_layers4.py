"""Exact bounded structural search for order3 mixed fixed2 case, 15 orbits + all4 fixed.
Layer inventory F2^2, projective directions PG(3,4). All fixed syndromes free.
Layer0 is union of same-layer secant hulls; other layers mixed secants plus all selected dirs.
Canonical first rank4 layer with basis; prune four quotient-layer monotonic excess budgets.
"""
from pg4_i8 import PTS,IDX,NORM,SCL,LINE,I2P,ALL,BASIS,cover,add,monomial_maps,bits
from itertools import combinations, permutations, product
from collections import Counter
import numpy as np,time,argparse,pathlib,json,math

def cross(P,Q):
    # interior directions only, for equal dirs count that dir; direct fixed cover handles endpoints
    C=0
    for p in P:
        for q in Q:
            C|=I2P[p] if p==q else LINE[p][q]^(I2P[p]|I2P[q])
    return C

def full_stabilizer(S):
    target=set(S);maps=[]
    def apply(x,cols):
        z=0
        for i,c in enumerate(cols):z^=SCL[(x>>(2*i))&3][c]
        return IDX[NORM[z]] if z else -1
    for q in permutations(S,4):
        raw=[PTS[i]for i in q]
        for ss0 in product((1,2,3),repeat=3):
            ss=(1,)+ss0;cols=[SCL[s][x]for s,x in zip(ss,raw)]
            if {apply(PTS[p],cols)for p in S}!=target:continue
            maps.append([apply(p,cols)for p in PTS])
    return np.array(maps,dtype=np.uint8)

def verify(layers):
    from pg4_i8 import SCL
    A={j<<8 for j in range(4)}
    for j,L in enumerate(layers):
        for p in L:
            A|={SCL[s][PTS[p]]|(j<<8)for s in (1,2,3)}
    assert len(A)==49 and {u^v for u in A for v in A}==set(range(1024))
    path=pathlib.Path(__file__).with_name('mixed4-witness.json');path.write_text(json.dumps(sorted(A-{0})))
    print("VERIFIED 48-COLUMN WITNESS",path,layers,flush=True)

class Search:
    def __init__(self,n,cap,sec):
        self.n=n;self.cap=cap;self.t0=time.monotonic();self.deadline=self.t0+sec
        self.count=Counter();self.cuts=Counter();self.nodes=0
        self.budget=[sum(n)+3*sum(math.comb(x,2)for x in n)-85]
        for d in (1,2,3):self.budget.append(sum(n)+3*sum(n[j]*n[j^d]for j in range(4)if j<j^d)-85)
        assert min(self.budget)>=0
    def stop(self):return self.nodes>self.cap or time.monotonic()>self.deadline
    def check_partial(self,Ls):
        t=[len(L)for L in Ls]+[0]*(4-len(Ls));direct=0
        C0=0
        for L in Ls:
            direct|=sum(I2P[p]for p in L);C0|=cover(L)
        if sum(t)+3*sum(math.comb(x,2)for x in t)-C0.bit_count()>self.budget[0]:
            self.cuts["layer0"]+=1;return False
        for d in (1,2,3):
            C=direct;raw=sum(t)
            for j,L in enumerate(Ls):
                l=j^d
                if j<l<len(Ls):
                    C|=cross(L,Ls[l]);raw+=3*len(L)*len(Ls[l])
            if raw-C.bit_count()>self.budget[d]:
                self.cuts["layer"+str(d)]+=1;return False
        return True
    def run(self):
        G0=monomial_maps()
        print("pattern",self.n,"budgets",self.budget,flush=True)
        GR=[G0]
        def layer(Ls,G):
            j=len(Ls)
            if j==4:verify(Ls);return False
            size=self.n[j]
            if size==0:return layer(Ls+[()],G)
            return grow(Ls,(),G,G,-1)
        def grow(Ls,S,G,PG,last):
            j=len(Ls);self.nodes+=1;self.count[(j,len(S))]+=1
            if self.nodes%1000==0 and self.stop():return False
            if not self.check_partial(Ls+[S]):return True
            if len(S)==self.n[j]:
                H=full_stabilizer(S) if j==0 else PG[np.all(np.sort(PG[:,S],axis=1)==np.array(sorted(S)),axis=1)]if S else PG
                return layer(Ls+[S],H)
            for p in range(last+1,85):
                if p in S or G[:,p].min()!=p:continue
                if not grow(Ls,S+(p,),G[G[:,p]==p],PG,p):return False
            return True
        done=grow([],BASIS,G0,G0,-1)
        print("counts",dict(self.count),"cuts",dict(self.cuts),"nodes",self.nodes,"seconds",round(time.monotonic()-self.t0,3),"exhausted",done,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,nargs=4,required=True);p.add_argument('--cap',type=int,default=1000000);p.add_argument('--secs',type=float,default=30);a=p.parse_args()
    assert sum(a.n)==15 and a.n[0]>=5
    Search(a.n,a.cap,a.secs).run()
