"""Bounded exact quotient search for A50=16 free C3 orbits + fixed {0,1}.
Can branch on rank4 primary layer; raw-minus-distinct cover excess per layer monotone.
"""
from pg4_i8 import PTS,IDX,NORM,SCL,LINE,I2P,ALL,BASIS,cover,monomial_maps
from mixed_layers4 import full_stabilizer,cross
from collections import Counter
import numpy as np,time,argparse,pathlib,json,math
F=(0,1)

def capacities(n):
    out=[sum(n)+3*sum(math.comb(x,2)for x in n)-85]
    for d in (1,2,3):out.append(sum(n[d^f]for f in F)+3*sum(n[j]*n[j^d]for j in range(4)if j<j^d)-85)
    return out

def patterns():
    for a in range(17):
        for b in range(a,17-a):
            for c in range((16-a-b)//2+1):
                n=(a,b,c,16-a-b-c)
                C=capacities(n)
                if min(C)>=0 and min(C[2:])>=2 and 4<=max(n)<=8:yield n

def verify(Ls):
    A={j<<8 for j in F}
    for j,L in enumerate(Ls):
        for p in L:A|={SCL[s][PTS[p]]|(j<<8)for s in (1,2,3)}
    assert len(A)==50 and {u^v for u in A for v in A}==set(range(1024))
    path=pathlib.Path(__file__).with_name('mixed2-witness.json');path.write_text(json.dumps(sorted(A-{0})))
    print("VERIFIED 49-COLUMN WITNESS",path,Ls,flush=True)

class Search:
    def __init__(self,n,primary,cap,sec,tight=False):
        self.n=n;self.primary=primary;self.cap=cap;self.t0=time.monotonic();self.deadline=self.t0+sec
        self.budget=capacities(n);self.count=Counter();self.cuts=Counter();self.nodes=0;self.Ls=[()for _ in n]
        remaining=[j for j in range(4)if j!=primary and n[j]]
        if tight:remaining.sort(key=lambda j:(self.budget[j^primary],-n[j]))
        else:remaining.sort(key=lambda j:(-n[j],self.budget[j^primary]))
        self.order=[primary]+remaining
    def stop(self):return self.nodes>self.cap or time.monotonic()>self.deadline
    def check_partial(self):
        Ls=self.Ls;t=list(map(len,Ls));P=[sum(I2P[p]for p in L)for L in Ls]
        C0=0
        for L in Ls:C0|=cover(L)
        if sum(t)+3*sum(math.comb(x,2)for x in t)-C0.bit_count()>self.budget[0]:
            self.cuts["layer0"]+=1;return False
        for d in (1,2,3):
            C=P[d^F[0]]|P[d^F[1]];raw=t[d^F[0]]+t[d^F[1]]
            overlap=False;future_overlap=False
            for j,L in enumerate(Ls):
                l=j^d
                if j<l:
                    C|=cross(L,Ls[l]);raw+=3*len(L)*len(Ls[l])
                    if P[j]&P[l]:overlap=True
                    if (t[j]<self.n[j] and self.n[l]>0) or (t[l]<self.n[l] and self.n[j]>0):future_overlap=True
            reserve=0
            if d in (2,3) and not overlap:
                if not future_overlap:self.cuts["fixed"+str(d)]+=1;return False
                reserve=2
            if raw-C.bit_count()+reserve>self.budget[d]:
                self.cuts["layer"+str(d)]+=1;return False
        return True
    def run(self):
        G0=monomial_maps()
        print("pattern",self.n,"budgets",self.budget,"order",self.order,flush=True)
        def layer(idx,G):
            if idx==len(self.order):verify(self.Ls);return False
            j=self.order[idx];self.Ls[j]=()
            res=grow(idx,(),G,G,-1)
            self.Ls[j]=()
            return res
        def grow(idx,S,G,PG,last):
            j=self.order[idx];self.Ls[j]=S
            self.nodes+=1;self.count[(j,len(S))]+=1
            if self.nodes%1000==0 and self.stop():return False
            if not self.check_partial():return True
            if len(S)==self.n[j]:
                H=full_stabilizer(S) if idx==0 else PG[np.all(np.sort(PG[:,S],axis=1)==np.array(sorted(S)),axis=1)]
                return layer(idx+1,H)
            for p in range(last+1,85):
                if p in S or G[:,p].min()!=p:continue
                if not grow(idx,S+(p,),G[G[:,p]==p],PG,p):return False
            return True
        done=grow(0,BASIS,G0,G0,-1)
        print("counts",dict(self.count),"cuts",dict(self.cuts),"nodes",self.nodes,"seconds",round(time.monotonic()-self.t0,3),"exhausted",done,flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--n',type=int,nargs=4);p.add_argument('--list',action='store_true')
    p.add_argument('--primary',type=int);p.add_argument('--cap',type=int,default=300000);p.add_argument('--secs',type=float,default=30)
    p.add_argument('--tight',action='store_true');a=p.parse_args()
    if a.list:
        for n in sorted(patterns(),key=lambda n:(capacities(n)[0],min(capacities(n)[1:]),n)):print(n,capacities(n))
    else:
        primary=a.primary if a.primary is not None else a.n.index(max(a.n))
        Search(a.n,primary,a.cap,a.secs,a.tight).run()
