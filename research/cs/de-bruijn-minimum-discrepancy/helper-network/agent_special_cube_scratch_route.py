"""Construct sparse direct-v routes via abundant-letter scratch tags.

The all-order algebra is in agent-special-sparse-tag-route.md. This is a
deterministic representative constructor and selected consistency controls,
not a brute-force source enumeration.
"""
from random import Random
from collections import Counter
from itertools import groupby
from k6_residual_hypercube_policy import policy
K=6
def free(w):
    return all(h in w or ((h-1)%K in w and (h+1)%K in w and w.index((h-1)%K)<len(w)-1-w[::-1].index((h+1)%K)) for h in range(K))
def sig(w):
    D=tuple((w[i-1]-a-(i==0))%K for i,a in enumerate(w));r=D.index(next(x for x in D if x));D=D[r:]+D[:r]
    E=[]
    for x in D:
        if x:E.append([x,0])
        else:E[-1][1]+=1
    return min(tuple(map(tuple,E[i:]+E[:i]))for i in range(len(E)))
def zerorun(w):return max(l for d,l in sig(w))
def direct(T):
    N=len(T)+1;Z=[i for i,a in enumerate(T)if a==0];O=[i for i,a in enumerate(T)if a==1]
    if not Z or not O:return None
    if len(Z)>=2 and O[0]<Z[0]and len(O)>=2:i=O[0]
    elif len(Z)>=2:i=Z[-2]
    elif len([i for i in O if i<Z[0]])>=2:i=Z[0]-1;assert T[i]==1
    else:return None
    if T==(0,0)+(1,)*(N-3):return None
    return (2,)+T[:i]+(4,)+T[i+1:],(4-T[i])%6

def route(v,gap):
    N=len(v);assert N>=250 and v[0]==2 and set(v)=={0,1,2,4} and v.count(4)==1
    if v==(2,4,1)+(0,)*(N-3):v=(2,)+(1,)*(N-3)+(4,0)
    major=max((0,1),key=v.count);minor=1-major
    assert v.count(minor)<=49
    W=list(v);r=(sum(W)-gap)%6;M=3*r+3;P=[(tuple(W),gap,'source')];protect=set()
    protect.add(next(i for i,a in enumerate(W)if i>W.index(4)and a==0))
    if major==0 and W.count(1)==1 and 0 in W[:W.index(1)]:
        protect.add(W.index(0))
    def edit(i,a,stage):
        nonlocal gap
        assert i>0 and W[i]!=a
        gap=(gap+a-W[i])%6;W[i]=a
        assert (sum(W)-gap)%6==r and free(W),(stage,i,W)
        P.append((tuple(W),gap,stage))
    special=major==0 and W.count(1)<=2
    runs=[];pos=0
    for a,G in groupby(W):
        l=len(tuple(G))
        if a==major:runs.append((l,pos))
        pos+=l
    l,p=max(runs)
    # Regular branch: choose first 5 before4 and after an actual retained
    # leading1. Because residual-cube marker is within 3 before last0 and
    # trailing ones<=2, there are abundant eligible positions before4.
    # Special branch: choose first 3 after a retained0 and index>=7.
    if special:
        guard=W.index(0);protect.add(guard)
        eligible=lambda i: i>=7 and i>guard and W[i]==0 and i not in protect
    else:
        leading=W.index(1);protect.add(leading)
        eligible=lambda i: leading<i<W.index(4) and W[i]==major and i not in protect
    if l>=N-12:
        i=next(i for i in range(p+l//3,p+2*l//3)if eligible(i))
    else:i=next(i for i in range(1,N)if eligible(i))
    if special:
        first3=i;edit(i,3,'special-create')
        protect.add(first3)
        j=next(i for i,a in enumerate(W)if a==major and i not in protect)
        second3=j;edit(j,3,'special-create');protect.add(second3)
        for _ in range(M):
            i=next(i for i,a in enumerate(W)if a==major and i not in protect)
            edit(i,5,'special-create')
        edit(second3,0,'activate');protect.remove(second3)
    else:
        edit(i,5,'create')
        assert zerorun(W)<N-13
        for _ in range(M-1):
            i=next(i for i,a in enumerate(W)if a==major and i not in protect)
            edit(i,5,'create')
            assert zerorun(W)<N-13
        if major==0:protect.add(W.index(0))
        i=next(i for i,a in enumerate(W)if i>=7 and a==major and i not in protect and (major!=0 or 0 in W[:i]))
        edit(i,3,'activate')
    assert zerorun(W)<N-13
    while W.count(minor)<52:
        i=next(i for i,a in enumerate(W)if a==major and i not in protect)
        edit(i,minor,'activate')
        assert zerorun(W)<N-13
    assert min(W.count(0),W.count(1))>=52
    # Now rich: move 4/5 and ordinary symbols outside first five
    # tail guard positions; 3 remains fixed at index>=7.
    for i in range(1,6):
        if W[i]==0:continue
        a=W[i];j=next(j for j in range(6,N)if W[j]==0)
        edit(j,a,'guard');edit(i,0,'guard')
    assert W[1:6]==[0]*5
    i=next(i for i in range(6,N)if W[i]==0)
    edit(i,4,'bridge')
    while W.count(5)>1:edit(W.index(5),3,'bridge')
    assert (W.count(3),W.count(4),W.count(5))==(3*r+3,2,1)
    assert min(W.count(0),W.count(1))>=50
    return r,P

if __name__=='__main__':
    N=250;R=Random(3013);globalmap={};stats=Counter()
    # Generate representative residual words exactly: initial 1-run,
    # first zero, then at most two ones anywhere after it.
    cases=set()
    for m in list(range(0,50))+list(range(N-55,N-1)):
        L=N-1;tail=L-m-1
        if tail<0:continue
        for c in range(min(2,tail)+1):
            p=list(range(1,tail+1))
            for seed in range(3):
                pos=(p[:c]if seed==0 else p[-c:]if seed==1 and c else R.sample(p,c))
                T=(1,)*m+(0,)+tuple(int(i in pos)for i in p)
                cases.add(T)
    for T in sorted(cases):
        s=policy(T)
        if s is None:continue
        v,g=s
        if min(v.count(0),v.count(1))>49:continue
        r,P=route(v,g);stats['routes']+=1
        for w,g,stage in P:
            key=sig(w)
            if key in globalmap:
                assert globalmap[key][0]==g,(key,g,stage,globalmap[key][0],globalmap[key][1])
            else:globalmap[key]=(g,stage)
            stats[stage]+=1
    print(dict(stats),'distinct orbits',len(globalmap))
