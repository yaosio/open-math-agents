"""Simultaneous cap-flexibility search via exact ribbon matrix cuts.
Searches mixed-cycle families in increasing connector surplus, sharing each witness across all cap requests.
"""
from mixed_core import graph,core,reconstruct,even_cycles,planar
from core_ribbon import intersection
from ribbon_twins import rank,compress
from itertools import product,combinations
from collections import Counter
import time

def solve(G,stats):
    n,A=graph(G);active={(v,tuple(sorted((a,b))),z) for v in range(n) for (a,_),(b,_) in combinations(A[v],2) for z in (0,1)};found={};C=even_cycles(G)
    # Target surplus ordering, generating only exact weighted disjoint family each pass.
    for d in range((n//2)%2,n//2+1,2):
        target=n//2-2+d
        E=[(b,c) for b,c in C if len(c)-2<=target];E.sort(key=lambda x:-len(x[1]))
        def families(at,used,left,chosen):
            if left==0:yield tuple(chosen);return
            for i in range(at,len(E)):
                b,c=E[i];w=len(c)-2
                if w<=left and not b&used:yield from families(i+1,used|b,left-w,chosen+[c])
        for F in families(0,0,target,[]):
            Q={v:tuple(sorted((c[i-1],c[(i+1)%len(c)]))) for c in F for i,v in enumerate(c)}
            if not any((v,p,z) in active for v,p in Q.items() for z in (0,1)):continue
            D=core(G,F);stats['families']+=1
            if D is None:stats['pseudo_excluded']+=1;continue
            for opt in product(*D[3]):
                ep={v:i for i,(u,w,_) in enumerate(opt) for v in (u,w)}
                # Absent connectors cannot realize nondefault.
                if not any((v,p,0) in active or (v in ep and (v,p,1) in active) for v,p in Q.items()):continue
                for Phase in product((0,1),repeat=len(F)-1):
                    phase=(0,)+Phase;X=intersection(F,phase,opt);stats['matrices']+=1
                    if X is None:stats['disconnected']+=1;continue
                    R,T=X;m=len(R);mask=(1<<m)-1;reduced,_,_,why=compress(R)
                    if reduced is None:stats['reject_'+why]+=1;continue
                    cache={}
                    def ns(x):
                        if x not in cache:cache[x]=rank(R,x)==x.bit_count()
                        return cache[x]
                    for x in range(1<<max(0,m-1)):
                        stats['partitions']+=1
                        if not ns(x) or not ns(mask^x):continue
                        col=x^T;bits={}
                        for v,p in Q.items():
                            e=ep.get(v)
                            nondefault=0
                            if e is not None:
                                w=x if col>>e&1 else mask^x
                                nondefault=int(ns(w^(1<<e)))
                            bits[v]=nondefault
                        news=[(v,p,bits[v]) for v,p in Q.items() if (v,p,bits[v]) in active]
                        if news:
                            # The simultaneous signature classification is backed up by actual cap removal.
                            w=opt,tuple(col>>i&1 for i in range(m)),phase
                            from cap_flexibility import is_nondefault
                            for v,p,b in news:assert is_nondefault(G,F,w,v)==bool(b),(G,F,v,b,w)
                            for q in news:found[q]=d;active.remove(q)
                        if not any((v,p,0) in active or (v in ep and (v,p,1) in active) for v,p in Q.items()):break
                    if not active:return found,active
        if not active:break
    return found,active
if __name__=='__main__':
    st=time.monotonic()
    for n in (4,6,8,10,12,14,16):
        S=Counter();Ds=Counter()
        for G in planar(n):
            f,l=solve(G,S);S['graphs']+=1;S['found']+=len(f);S['unresolved']+=len(l);Ds.update((q[2],d) for q,d in f.items())
            if l:print('unresolved',n,len(l),G,flush=True)
        print(n,S,'surplus histogram',sorted(Ds.items()),'sec',time.monotonic()-st,flush=True)
