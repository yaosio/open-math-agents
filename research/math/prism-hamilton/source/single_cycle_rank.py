"""Single-cycle sufficient witness criterion: noncrossing page rank repair,
including exact polynomial selection among same-parity tree endpoint pairs.
Uses potential interlacement graph of *groups*, no planar embedding needed.
"""
from collections import deque,Counter
from itertools import product
from mixed_core import core,reconstruct
from core_ribbon import traced_core
from ribbon_twins import rank

def basis_partition(groups,target,maximal=False):
    """One element per group, independent in a binary linear matroid."""
    E=[];by=[]
    for g,L in enumerate(groups):
        by.append([])
        for j,x in enumerate(L):
            if x:by[g].append(len(E));E.append((g,j,x))
    I=set()
    while len(I)<target:
        cur=sorted(I);B={}
        for j,e in enumerate(cur):
            x=E[e][2];w=1<<j
            while x:
                p=x.bit_length()-1
                if p not in B:B[p]=(x,w);break
                z,m=B[p];x^=z;w^=m
            assert x
        used={E[e][0] for e in cur};src=[i for i,(g,j,x) in enumerate(E) if g not in used];prev={i:None for i in src};Q=deque(src);sink=None
        while Q:
            e=Q.popleft();g,j,x=E[e]
            if e in I:nxt=(v for v in by[g] if v not in I)
            else:
                w=0
                while x:
                    p=x.bit_length()-1
                    if p not in B:break
                    u,m=B[p];x^=u;w^=m
                if x:sink=e;break
                nxt=(cur[j] for j in range(len(cur)) if w>>j&1)
            for v in nxt:
                if v not in prev:prev[v]=e;Q.append(v)
        if sink is None:
            if maximal:break
            return None
        path=[];e=sink
        while e is not None:path.append(e);e=prev[e]
        I.symmetric_difference_update(path)
    return [(E[e][0],E[e][1]) for e in I]

def cross(a,b,c,d):return (a<c<b)!=(a<d<b)
def repair(bits,page,bad):
    n=len(bits);A=[i for i in range(n) if not page[i]];B=[i for i in range(n) if page[i]]
    ba=[i for i in A if bad[i]];bb=[i for i in B if bad[i]];ga=[i for i in A if not bad[i]];gb=[i for i in B if not bad[i]]
    def col(i,S):return sum(1<<j for j,v in enumerate(S) if bits[i]>>v&1)
    # all bad B vertices partitioned into independent against bad A or good A
    W=basis_partition([[col(i,ba),col(i,ga)<<len(ba)] for i in bb],len(bb))
    if W is None:return None
    Ib={bb[i] for i,j in W if j==0};Kb=set(bb)-Ib
    # Extend chosen bad-B columns to a basis using remaining bad columns.
    def span(S):
        piv={}
        for s in S:
            x=col(s,ba)
            while x:
                p=x.bit_length()-1
                if p in piv:x^=piv[p]
                else:piv[p]=x;break
        return len(piv)
    for v in sorted(Kb):
        if span(Ib|{v})>len(Ib):Ib.add(v);Kb.remove(v)
    Yb=set(Ib)
    for v in gb:
        if span(Yb|{v})>len(Yb):Yb.add(v)
        if len(Yb)==len(ba):break
    if len(Yb)!=len(ba):return None
    W=basis_partition([[col(i,sorted(Kb))] for i in ga],len(Kb));assert W is not None
    Ya={ga[i] for i,j in W};R=(set(A)-Ya)|Yb
    m=sum(1<<i for i in R);full=(1<<n)-1
    assert rank(bits,m)==m.bit_count() and rank(bits,full^m)==n-m.bit_count()
    return tuple(int(i in R) for i in range(n))

def solve(G,C):
    D=core(G,(C,))
    if not D:return None
    P={v:i for i,v in enumerate(C)}
    O=[tuple(o for o in group if len(group)==1 or (P[o[0]]-P[o[1]])%2==0) for group in D[3]]
    assert all(O)
    E=[[tuple(sorted((P[u],P[v]))) for u,v,_ in group] for group in O];n=len(E);A=[[] for _ in E]
    for i in range(n):
        for j in range(i):
            if any(cross(*a,*b) for a in E[i] for b in E[j]):A[i].append(j);A[j].append(i)
    pages=[-1]*n
    for i in range(n):
        if pages[i]>=0:continue
        pages[i]=0;Q=[i]
        for u in Q:
            for v in A[u]:
                if pages[v]<0:pages[v]=1-pages[u];Q.append(v)
                assert pages[v]!=pages[u]
    bad=[len(group)==1 and sum(group[0])%2==1 for group in E]
    # A tree with exactly one same-parity option is never bad; direct odd-index
    # chords are the only forced bad diagonals.
    chosen=[0]*n
    for c in (0,1):
        B=[E[i][0] for i in range(n) if pages[i]==c and bad[i]]
        ids=[i for i in range(n) if pages[i]!=c]
        M=[[sum(1<<j for j,b in enumerate(B) if cross(*a,*b)) for a in E[i]] for i in ids]
        W=basis_partition(M,len(B))
        if W is None:return None
        for i,j in W:chosen[ids[i]]=j
    ends=[E[i][j] for i,j in enumerate(chosen)];R=[sum(1<<j for j,b in enumerate(ends) if i!=j and cross(*a,*b))|((not bad[i])<<i) for i,a in enumerate(ends)]
    cols=repair(R,pages,bad);assert cols is not None
    opt=tuple(O[i][j] for i,j in enumerate(chosen));out=opt,cols,(0,)
    reconstruct(G,(C,),out)
    return out
if __name__=='__main__':
    from mixed_core import planar,even_cycles
    import time
    S=Counter();t=time.monotonic()
    for n in (6,8,10,12,14):
        for G in planar(n):
            for _,C in even_cycles(G,n):
                D=core(G,(C,))
                if D is None:continue
                S['eligible']+=1
                if solve(G,C):S['witness']+=1
        print(n,S,'seconds',time.monotonic()-t,flush=True)
