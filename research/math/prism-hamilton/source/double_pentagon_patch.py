"""Bounded structural diagnostic for direct reductions of adjacent pentagons.
Enumerate every connected simple planar tree/unicycle patch with six outer ports
and fewer than eight base vertices, cyclic order fixed, up to long symmetries.
Reject by first impossible port coloring or exact unmatched exterior signature.
"""
from local_replacement import sig
from functools import lru_cache
from itertools import product
from collections import Counter
import time,json
@lru_cache(None)
def bt(t):
    if t==0:return (None,)
    return tuple((a,b) for j in range(t) for a in bt(j) for b in bt(t-1-j))
def partitions(t,k):
    if k==1:yield (t,);return
    for j in range(t+1):
        for q in partitions(t-j,k-1):yield (j,)+q
def make_tree(t):
    E=[];P=[0];n=1
    def build(v,x):
        nonlocal n
        if x is None:P.append(v);return
        u=n;n+=1;E.append((u,v));build(u,x[0]);build(u,x[1])
    build(0,t[0]);build(0,t[1])
    return E,P,n
def make_unicycle(c,forest):
    E=[(i,(i+1)%c) for i in range(c)];P=[];n=c
    def build(v,x):
        nonlocal n
        if x is None:P.append(v);return
        u=n;n+=1;E.append((u,v));build(u,x[0]);build(u,x[1])
    for v,t in enumerate(forest):build(v,t)
    return E,P,n
def colors(s):return tuple(sorted(a for p in s[0] for a in p))
def remap(s,shift,rev=False):
    def f(a):return a//6*6+(((-a%6) if rev else a%6)+shift)%6
    return tuple(tuple(sorted(tuple(sorted(map(f,p))) for p in M)) for M in s)
def main():
    L=[(0,1),(1,2),(2,6),(6,3),(3,4),(4,5),(5,7),(7,0),(6,7)]
    long,_=sig(L,list(range(6)),8);LC={colors(s) for s in long}
    X=[('tree',*make_tree(x)) for x in bt(4)]
    for c in range(3,7):
        for p in partitions(6-c,c):
            for F in product(*(bt(t) for t in p)):X.append(('cycle',*make_unicycle(c,F)))
    st=time.monotonic();T=Counter();rows=[]
    for kind,G,P,n in X:
        assert len(P)==6 and n in (4,6)
        short,_=sig(G,P,n)
        for shift in range(6):
            # Full reflection is already included among ordered rooted trees/forests.
            T['patch_rotations']+=1
            fail=None;unmatched=None
            for s,m in short.items():
                q=remap(s,shift)
                if q not in long:unmatched=(q,m)
                if colors(q) not in LC:fail=(q,m);break
            if fail:
                T['impossible_colors']+=1;rows.append(dict(kind=kind,G=G,P=P,n=n,shift=shift,bad=fail))
            elif unmatched:T['matching_only_failure']+=1;print('possible colors but matching failed',kind,G,P,shift,flush=True)
            else:T['universal']+=1;print('UNIVERSAL',kind,G,P,shift,flush=True)
        T['patches']+=1
    print(T,'seconds',time.monotonic()-st,flush=True)
    json.dump(rows,open('prism-hamilton/notes/double-pentagon-patch-failures.json','w'))
if __name__=='__main__':main()
