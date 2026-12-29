"""Alternate exact page-rank improvements allowing opposite-parity tree options.
No proof of convergence to zero; exact positive witnesses, never refutation.
"""
from single_cycle_rank import basis_partition,cross,repair
from mixed_core import core,reconstruct
from collections import Counter
import random,time

def solve(G,C,rounds=6,rng=None,stats=None):
    D=core(G,(C,))
    if not D:return None
    P={v:i for i,v in enumerate(C)};O=D[3];E=[[tuple(sorted((P[u],P[v]))) for u,v,_ in group] for group in O];n=len(E);A=[[] for _ in E]
    for i in range(n):
        for j in range(i):
            if any(cross(*a,*b) for a in E[i] for b in E[j]):A[i].append(j);A[j].append(i)
    page=[-1]*n
    for i in range(n):
        if page[i]>=0:continue
        page[i]=0;Q=[i]
        for u in Q:
            for v in A[u]:
                if page[v]<0:page[v]=1-page[u];Q.append(v)
                assert page[v]!=page[u]
    good=[[j for j,a in enumerate(group) if sum(a)%2==0] for group in E];choice=[(L[0] if L else 0) for L in good]
    if rng is None:rng=random.Random(917)
    def rk(V):
        B={}
        for x in V:
            while x:
                j=x.bit_length()-1
                if j in B:x^=B[j]
                else:B[j]=x;break
        return len(B)
    def state():
        ends=[E[i][j] for i,j in enumerate(choice)];bad=[sum(a)%2==1 for a in ends]
        R=[sum(1<<j for j,b in enumerate(ends) if i!=j and cross(*a,*b))|((not bad[i])<<i) for i,a in enumerate(ends)]
        deficits=[]
        for c in (0,1):
            B=[R[i] for i in range(n) if page[i]==c and bad[i]]
            deficits.append(len(B)-rk(B))
        return ends,bad,R,deficits
    seen=set()
    for tr in range(rounds+1):
        ends,bad,R,df=state()
        if stats is not None:stats['rounds']+=1
        if not sum(df):
            cols=repair(R,page,bad);assert cols is not None
            opt=tuple(O[i][j] for i,j in enumerate(choice));W=opt,cols,(0,);reconstruct(G,(C,),W);return W
        if tr==rounds or tuple(choice) in seen:break
        seen.add(tuple(choice))
        for c in (0,1):
            ends,bad,R,old=state()
            # Maximize rank of bad rows in other page, choose columns on c.
            B=[ends[i] for i in range(n) if page[i]!=c and bad[i]];ids=[i for i in range(n) if page[i]==c]
            M=[[sum(1<<j for j,b in enumerate(B) if cross(*a,*b)) for a in E[i]] for i in ids]
            W=basis_partition(M,len(B),maximal=True);assert W is not None
            # Fresh options then overwrite basis choices.
            for i in ids:
                choice[i]=rng.choice(good[i]) if good[i] else 0
            for i,j in W:choice[ids[i]]=j
            want=len(W)
            # Remove every nonessential bad choice; fixed bad chords have no good option.
            again=True
            while again:
                again=False
                for k,i in enumerate(ids):
                    if not good[i] or choice[i] in good[i]:continue
                    oldj=choice[i]
                    for j in good[i]:
                        choice[i]=j
                        if rk([M[q][choice[v]] for q,v in enumerate(ids)])==want:again=True;break
                    else:choice[i]=oldj
            _,_,_,new=state()
            assert sum(new)<=sum(old),(old,new)
    return None

if __name__=='__main__':
    from mixed_core import planar,even_cycles
    from single_cycle_rank import solve as original
    S=Counter();t=time.monotonic()
    for n in (6,8,10,12,14):
        for G in planar(n):
            for _,C in even_cycles(G,n):
                if core(G,(C,)) is None:continue
                S['eligible']+=1
                if original(G,C):S['old']+=1;continue
                if solve(G,C,stats=S):S['extra']+=1
        print(n,S,'seconds',time.monotonic()-t,flush=True)
