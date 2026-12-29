"""Polynomial one-sided witness search for fixed mixed family/connectors,
allowing ordinary bands and independently optional/twistable flexible bands.
Reference Euler trace uses dummy tree only; duplicated dummy rows forced
into both red/blue matrices. GF(256) exact arithmetic. Verify actual traces.
"""
import numpy as np
from symmetric_partition import MUL,INV,inverse,remove_row_col,binary
from core_ribbon import intersection,traced_core

def expanded(C,opt,phase):
    k=len(C);n=1+max(max(c) for c in C);out=[];dummies=[]
    for j,c in enumerate(C):
        cnt=k-1 if j==0 else 1
        if k==1:cnt=0
        extra=list(range(n,n+2*cnt));n+=2*cnt
        out.append((c[0],*extra,*c[1:]));dummies.append(extra[::2])
    dummy=[(dummies[0][i-1],dummies[i][0],()) for i in range(1,k)]
    R,T=intersection(tuple(out),phase,tuple(dummy)+tuple(opt));assert T==(1<<(k-1))-1
    return R,tuple(out),dummy

def update_diag(G,i,delta):
    c=G[:,i];den=1^int(MUL[delta,G[i,i]])
    if not den:return None
    u=MUL[MUL[delta,INV[den]],c]
    return G^MUL[u[:,None],c[None,:]]

def solve(C,opt,flexible,force_red=(),force_blue=(),force_unused=(),fixed_twist=(),attempts=4,rng=None,phase=None,allow_twist=False):
    m=len(opt);k=len(C);h=k-1;n=m+2*h
    assert n<256
    if not n:return ((),(),(),())
    if phase is None:phase=(0,)*k
    R,CC,dummy=expanded(C,opt,phase);R=binary(R)
    f=set(flexible);ar=set(force_red);ab=set(force_blue);skip=set(force_unused);ft=set(fixed_twist)
    assert not ar&ab and not (ar|ab)&skip and not f&ft
    # Each actual connector i is placed first; dummy red and dummy blue slots follow.
    pos=list(range(h,h+m))+list(range(h))
    A=np.zeros((n,n),dtype=np.uint8);B=A.copy()
    q=R[np.ix_(pos,pos)];A[:m+h,:m+h]=q
    ids=list(range(m))+list(range(m+h,n));B[np.ix_(ids,ids)]=q
    for i in ft:A[i,i]^=1;B[i,i]^=1
    for i in ab|skip:A[i,:]=A[:,i]=0
    for i in ar|skip:B[i,:]=B[:,i]=0
    if rng is None:rng=np.random.default_rng()
    for _ in range(attempts):
        d=rng.integers(0,256,n,dtype=np.uint8)
        X=A.copy();Y=MUL[d[:,None],MUL[B,d[None,:]]];Z=np.zeros((n,n),dtype=np.uint8)
        for i in (f-skip if allow_twist else ()):
            if i not in ab:X[i,i]^=rng.integers(0,256,dtype=np.uint8)
            if i not in ar:Y[i,i]^=MUL[MUL[d[i],d[i]],rng.integers(0,256,dtype=np.uint8)]
        # Forced-red or -blue flexible may still be harmless in that color:
        # force_red/blue restricts active color, not mandatory activity.
        for i in f|skip:Z[i,i]=rng.integers(0,256,dtype=np.uint8)
        M=inverse(X^Y^Z)
        if M is None:continue
        reds=[];blues=[];unused=[];tx=[];ty=[]
        for i in range(m):
            W=None
            for j,(U,V) in enumerate(((Y,Z),(X,Z),(X,Y))):
                W=remove_row_col(M,U^V,i)
                if W is not None:break
            assert W is not None
            U[i,:]=U[:,i]=V[i,:]=V[:,i]=0;M=W
            (reds,blues,unused)[j].append(i)
        # dummy masks already force correct assignment. Resolve actual twist variables.
        for S,L,base,scale,T in ((X,reds,A,np.ones(n,dtype=np.uint8),tx),(Y,blues,B,MUL[d,d],ty)):
            for i in L:
                if i in f and allow_twist:
                    a=MUL[base[i,i],scale[i]];v=S[i,i]^a;W=update_diag(M,i,v)
                    if W is None:
                        a^=scale[i];W=update_diag(M,i,S[i,i]^a);assert W is not None
                        T.append(i)
                    S[i,i]=a;M=W
                elif i in ft:T.append(i)
        assert set(reds)|set(blues)|set(unused)==set(range(m))
        assert set(unused)<=f|skip and not set(reds)&(ab|skip) and not set(blues)&(ar|skip)
        # All dummy bands removed from physical graph. Verify both actual traces.
        assert len(traced_core(C,phase,opt,sum(1<<i for i in reds),twisted=tx))==1,(C,opt,reds,tx)
        assert len(traced_core(C,phase,opt,sum(1<<i for i in blues),twisted=ty))==1,(C,opt,blues,ty)
        return reds,blues,unused,tuple(tx+ty)
    return None

if __name__=='__main__':
    from itertools import product
    import random,time
    from mixed_core import planar,families,core
    r=random.Random(771);ng=np.random.default_rng(771);st=time.monotonic();counts=[0,0]
    for n in (6,8,10,12):
        for G in planar(n):
            for C in families(G):
                D=core(G,C)
                if D is None:continue
                opt=tuple(r.choice(o) for o in D[3]);m=len(opt)
                f={i for i in range(m) if r.randrange(2)}
                a={i for i in range(m) if r.randrange(8)==0};b={i for i in range(m) if i not in a and r.randrange(8)==0}
                skip={i for i in f-a-b if r.randrange(5)==0};ft={i for i in set(range(m))-f-a-b if r.randrange(4)==0}
                def options(i):
                    if i in skip:return [(2,0)]
                    t=[(c,z) for c in (0,1) if (i not in a or c==0) and (i not in b or c==1) for z in ((0,1) if i in f else (int(i in ft),))]
                    if i in f:t.append((2,0))
                    return t
                phase=tuple(r.randrange(2) for _ in C);good=False
                for X in product(*(options(i) for i in range(m))):
                    tw={i for i,(c,z) in enumerate(X) if z}
                    if all(len(traced_core(C,phase,opt,sum(1<<i for i,(c,z) in enumerate(X) if c==col),twisted=tw))==1 for col in (0,1)):
                        good=True;break
                w=solve(C,opt,f,a,b,skip,ft,attempts=6,rng=ng,phase=phase)
                assert (w is not None)==good,(C,opt,f,a,b,skip,ft,w,good)
                counts[good]+=1
        print(n,counts,time.monotonic()-st,flush=True)
