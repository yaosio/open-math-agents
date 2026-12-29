"""All three majority pairings for a 3-port fragment with prescribed distinct opposite-layer exits.
A cap-compatible solution uses either type0 (third pair together) or type1.
Type2 is same-layer pairing: ordinary capped majority trace splits into exactly two circuits,
connector deletion merges them, so a crossed cap closure restores one. All witnesses checked
by actual cap removal, no need to build/assume the twisted closure in full prism.
"""
from mixed_core import graph,core,reconstruct,even_cycles,planar
from core_ribbon import intersection
from ribbon_twins import rank,compress
from principal_det import Principal
from itertools import product,combinations
from collections import Counter
from functools import lru_cache
import time

def fragment_type(G,F,w,cap):
    n,A=graph(G);D=reconstruct(G,F,w,require_connected=False);deg=[[0]*(2*n) for _ in range(2)];adj=[{v:[] for v in range(2*n+6)} for _ in (0,1)]
    def add(col,u,v):adj[col][u].append(v);adj[col][v].append(u)
    ports={e:j for j,(v,e) in enumerate(A[cap])};cnt=[0,0];common=None
    for e,(u,v) in enumerate(G):
        for z in (0,1):
            col=D[e]>>z&1;deg[col][u+n*z]+=1;deg[col][v+n*z]+=1
            if cap in (u,v):
                out=v if u==cap else u;add(col,out+n*z,2*n+ports[e]+3*z);cnt[col]+=1
                if D[e] in (0,3):common=ports[e]
            else:add(col,u+n*z,v+n*z)
    for v in range(n):
        if v==cap:continue
        c=int(deg[1][v]==1);add(c,v,v+n)
    maj=cnt.index(4);assert common is not None and cnt[1-maj]==2
    M=[]
    for col in (0,1):
        seen=set();pairs=[]
        for v in adj[col]:
            if v in seen or not adj[col][v]:continue
            seen.add(v);q=[v];ends=[]
            for u in q:
                if u>=2*n:ends.append(u-2*n)
                for a in adj[col][u]:
                    if a not in seen:seen.add(a);q.append(a)
            if len(ends)!=2:return None
            pairs.append(tuple(sorted(ends)))
        assert len(pairs)==(2 if col==maj else 1)
        if col==maj:M=pairs
    if (common,common+3) in M:return 0
    if all((u<3)!=(v<3) for u,v in M):return 1
    if all((u<3)==(v<3) for u,v in M):return 2
    raise AssertionError(M)

@lru_cache(maxsize=30000)
def signature_table(R,T):
    m=len(R);mask=(1<<m)-1;ns=Principal(R);table=[{} for _ in range(m)];normal=None;tests=0
    for x in range(1<<max(0,m-1)):
        tests+=1;red=ns(x);blue=ns(mask^x)
        if not red and not blue:continue
        col=x^T
        if red and blue:
            if normal is None:normal=x
            for e in range(m):
                w=x if col>>e&1 else mask^x;z=int(ns(w^(1<<e)));table[e].setdefault(z,x)
        else:
            for e in range(m):
                if bool(col>>e&1)==bool(not red):
                    w=x if not red else mask^x
                    if ns(w^(1<<e)):table[e].setdefault(2,x)
        if normal is not None and all(len(t)==3 for t in table):break
    return normal,table,tests

def solve(G,stats,want=2,allowed_types=(0,1,2)):
    n,A=graph(G);active={(v,tuple(sorted((a,b)))) for v in range(n) for (a,_),(b,_) in combinations(A[v],2)};types={q:set() for q in active};found={};C=even_cycles(G)
    for d in range((n//2)%2,n//2+1,2):
        target=n//2-2+d;E=[(b,c) for b,c in C if len(c)-2<=target];E.sort(key=lambda x:-len(x[1]))
        def families(at,used,left,chosen):
            if left==0:yield tuple(chosen);return
            for i in range(at,len(E)):
                b,c=E[i];w=len(c)-2
                if w<=left and not b&used:yield from families(i+1,used|b,left-w,chosen+[c])
        for F in families(0,0,target,[]):
            Q={v:tuple(sorted((c[i-1],c[(i+1)%len(c)]))) for c in F for i,v in enumerate(c)}
            if not any((v,p) in active for v,p in Q.items()):continue
            D=core(G,F);stats['families']+=1
            if D is None:stats['pseudo_excluded']+=1;continue
            for opt in product(*D[3]):
                ep={v:i for i,(u,w,_) in enumerate(opt) for v in (u,w)}
                if not any((v,p) in active and (v in ep or 0 not in types[v,p]) for v,p in Q.items()):continue
                for Phase in product((0,1),repeat=len(F)-1):
                    phase=(0,)+Phase;X=intersection(F,phase,opt);stats['matrices']+=1
                    if X is None:stats['disconnected']+=1;continue
                    R,T=X;m=len(R);mask=(1<<m)-1
                    # Need BOTH colors rank full OR one rank defect exactly one. Thus full matrix rank >= ceil((m-1)/2).
                    if 2*rank(R,mask)<m-1:stats['rank_excluded']+=1;continue
                    before=signature_table.cache_info();normal,table,tests=signature_table(tuple(R),T)
                    if signature_table.cache_info().hits>before.hits:stats['cache_hits']+=1
                    else:stats['partitions']+=tests
                    for v,p in Q.items():
                        if (v,p) not in active:continue
                        e=ep.get(v);options=({0:normal} if normal is not None else {}) if e is None else table[e]
                        for z,x in options.items():
                            if z not in allowed_types or z in types[v,p]:continue
                            col=x^T;w=opt,tuple(col>>i&1 for i in range(m)),phase
                            assert fragment_type(G,F,w,v)==z,(G,F,v,z,w,fragment_type(G,F,w,v))
                            types[v,p].add(z);found[v,p,z]=d
                            if len(types[v,p])==want:active.remove((v,p));break
                    if not active:return found,active
    return found,active
if __name__=='__main__':
    t=time.monotonic()
    for n in (4,6,8,10,12,14,16):
        S=Counter();H=Counter()
        for G in planar(n):
            f,l=solve(G,S);S['graphs']+=1;S['found']+=len(f);S['unresolved']+=len(l);H.update((q[2],d) for q,d in f.items())
            if l:print('unresolved',n,len(l),G,flush=True)
        print(n,S,'surplus histogram',sorted(H.items()),'sec',time.monotonic()-t,flush=True)
