"""Exact local condition: smoothed central cap equal exit + new paired edge mixed.
Covers precisely 12 of 72 exact signatures at the basic pentagon interface.
"""
from local_replacement import sig
from itertools import product
from collections import Counter
L,_=sig([(i,(i+1)%5) for i in range(5)],list(range(5)),5)
A,_=sig([], [0,0,0],1);S={}
for x,b in A.items():
    p=lambda i:2+i if i<3 else 4+i
    for c0,c1 in product((0,1),repeat=2):
        r,q=[list(tuple(sorted(map(p,pair))) for pair in side) for side in x]
        (r if c0 else q).append((0,1));(r if c1 else q).append((5,6));k=tuple(sorted(r)),tuple(sorted(q));m=min(x,key=len)[0]
        want=m[0]%3==m[1]%3 and c0!=c1
        assert (k in L)==want
        S[k]=want
assert len(S)==72 and sum(S.values())==12
print('Exact basic pentagon transfer: 12/72, iff equal-exit cap and mixed direct edge.')
# Two symmetry representatives, independent direct degree and pairing replay.
from collections import defaultdict
E=[(i+5*z,(i+1)%5+5*z) for z in range(2) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i,i+10) for i in range(10)]
for k,mask in [(2,4450996),(3,8778354)]:
    expected_red=tuple(sorted(((0,1),(k,k+5))))
    other=[i for i in (2,3,4) if i!=k]
    expected_blue=tuple(sorted(((5,6),tuple(other),tuple(i+5 for i in other))))
    for col,want in [(1,expected_red),(0,expected_blue)]:
        g=defaultdict(list)
        for i,(u,v) in enumerate(E):
            if (mask>>i&1)==col:g[u].append(v);g[v].append(u)
        assert all(len(g[i])==2 for i in range(10))
        seen=set();pairs=[]
        for u in g:
            if u in seen:continue
            q=[u];seen.add(u)
            for v in q:
                for a in g[v]:
                    if a not in seen:seen.add(a);q.append(a)
            ends=tuple(sorted(v-10 for v in q if v>=10));assert len(ends)==2;pairs.append(ends)
        assert tuple(sorted(pairs))==want
print('Both symmetry representatives independently verified, colors/layer swap/reflection cover 12.')
