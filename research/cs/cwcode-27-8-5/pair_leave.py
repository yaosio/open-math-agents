"""Bounded exact pair-or-leave feasibility search, optional fixed deficit orbit.
No solver timeout is a negative claim. Each pair is either covered by a unique matching block or is in the leave.
"""
from two_star import CASES, generate, check_pack
import argparse,time,json,pathlib,math
from itertools import combinations

def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x-=b

class Search:
    def __init__(self,c,cap,time_s,deficit=None):
        self.c=c;self.cap=cap;self.deadline=time.monotonic()+time_s;self.nodes=0;self.forced=0;self.maxdepth=0
        self.K=len(c.pairlist);self.N=len(c.candidates)
        self.pe=[(a-2,b-2)for a,b in c.pairlist];self.bp=[tuple(p-2 for p in B)for B in c.candidates]
        idx={P:i for i,P in enumerate(c.pairlist)}
        self.pairs=[tuple(idx[P]for P in combinations(B,2))for B in c.candidates]
        self.blockmask=[sum(1<<p for p in L)for L in self.pairs]
        self.inc=[0]*self.K;self.pinc=[0]*25;self.pedges=[0]*25
        for b,L in enumerate(self.pairs):
            for e in L:self.inc[e]|=1<<b
            for p in self.bp[b]:self.pinc[p]|=1<<b
        for e,(p,q) in enumerate(self.pe):self.pedges[p]|=1<<e;self.pedges[q]|=1<<e
        self.conf=[]
        for L in self.pairs:
            x=0
            for e in L:x|=self.inc[e]
            self.conf.append(x)
        self.base=[self.pedges[p].bit_count()-4*c.caps[p]for p in range(25)]
        self.special=[6 in c.labels[p+2]for p in range(25)]
        self.fixed=deficit
        if deficit is not None:
            self.D=[deficit.count(p)for p in range(25)]
            self.target=[c.caps[p]-self.D[p]for p in range(25)]
            self.quota=[self.base[p]+4*self.D[p]for p in range(25)]
        else:
            self.target=list(c.caps)
        self.best=[]
    def dfs(self,U,A,rem,leaves,chosen):
        self.nodes+=1
        if len(chosen)>self.maxdepth:
            self.maxdepth=len(chosen);self.best=chosen[:]
            if self.maxdepth>=18:print("deep",self.nodes,self.maxdepth,flush=True)
        if self.nodes>self.cap or (self.nodes%1000==0 and time.monotonic()>self.deadline):return "time"
        if len(chosen)==20:return chosen
        if not U:return None
        # mutable copy for deterministic propagation
        rem=rem[:];leaves=leaves[:];chosen=chosen[:]
        while True:
            if self.fixed is None:
                D=[max(0,(leaves[p]-self.base[p]+3)//4)for p in range(25)]
                excess=sum(D)
                if excess>2 or any(D[p] and self.special[p]for p in range(25)):return None
                maxD=[0 if self.special[p] else min(rem[p],2-excess+D[p])for p in range(25)]
                if any(maxD[p]<D[p]for p in range(25)):return None
                quota=[self.base[p]+4*maxD[p]for p in range(25)]
                minimum=[rem[p]-maxD[p]for p in range(25)]
            else:
                quota=self.quota;minimum=rem
                if any(leaves[p]>quota[p]for p in range(25)):return None
            if len(chosen)==20:return chosen
            if sum(leaves)>56:return None
            forcedleave=None; forcedblock=None;best=None
            # point candidate counts/available neighbors lower bound
            for p in range(25):
                if minimum[p]>0:
                    if (A&self.pinc[p]).bit_count()<minimum[p]:return None
                    if (U&self.pedges[p]).bit_count()<4*minimum[p]:return None
            for e in bits(U):
                p,q=self.pe[e]
                B=A&self.inc[e];n=B.bit_count()
                leaveok=leaves[p]<quota[p] and leaves[q]<quota[q]
                if not n:
                    if not leaveok:return None
                    forcedleave=e;break
                if n==1 and not leaveok:
                    forcedblock=(B&-B).bit_length()-1;break
                # minimize branching count; prefer stricter endpoints/tighter points
                score=(n+int(leaveok),int(leaveok),min(quota[p]-leaves[p],quota[q]-leaves[q]),-minimum[p]-minimum[q])
                if best is None or score<best[0]:best=(score,e,B,leaveok)
            if forcedleave is not None:
                e=forcedleave;p,q=self.pe[e];leaves[p]+=1;leaves[q]+=1
                U^=1<<e;A&=~self.inc[e];self.forced+=1;continue
            if forcedblock is not None:
                b=forcedblock
                if any(rem[p]<=0 for p in self.bp[b]):return None
                for p in self.bp[b]:
                    rem[p]-=1
                    if not rem[p]:A&=~self.pinc[p]
                U&=~self.blockmask[b];A&=~self.conf[b];chosen.append(b);self.forced+=1;continue
            break
        if best is None:return None
        _,e,B,leaveok=best
        # Try best packing branches first: prefer options retaining many active choices.
        opts=sorted(bits(B), key=lambda b: (sum(minimum[p] for p in self.bp[b]),(A&~self.conf[b]).bit_count()),reverse=True)
        for b in opts:
            nrem=rem[:];NA=A&~self.conf[b]
            for p in self.bp[b]:
                nrem[p]-=1
                if not nrem[p]:NA&=~self.pinc[p]
            r=self.dfs(U&~self.blockmask[b],NA,nrem,leaves,chosen+[b])
            if r is not None:return r
        if leaveok:
            p,q=self.pe[e];L=leaves[:];L[p]+=1;L[q]+=1
            r=self.dfs(U^(1<<e),A&~self.inc[e],rem,L,chosen)
            if r is not None:return r
        return None
    def run(self):
        s=time.monotonic();r=self.dfs((1<<self.K)-1,(1<<self.N)-1,self.target,[0]*25,[])
        print(self.c.name,"deficit",self.fixed,"status",("TIME"if r=="time"else "UNSAT"if r is None else "FOUND"),
              "nodes",self.nodes,"forced",self.forced,"maxdepth",self.maxdepth,"seconds",round(time.monotonic()-s,3),flush=True)
        if isinstance(r,list):
            B=self.c.fixed+[self.c.candidates[i]for i in r]
            assert len(B)==32 and check_pack(B)
            p=pathlib.Path(__file__).with_name("candidate_"+self.c.name+".json")
            p.write_text(json.dumps(B));print("VERIFIED WITNESS",p,flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser();p.add_argument("--case",required=True);p.add_argument("--nodes",type=int,default=100000)
    p.add_argument("--seconds",type=float,default=15);p.add_argument("--fixed",nargs=2,type=int)
    a=p.parse_args();c=generate(next(s for s in CASES if s[0]==a.case))
    Search(c,a.nodes,a.seconds,a.fixed).run()
