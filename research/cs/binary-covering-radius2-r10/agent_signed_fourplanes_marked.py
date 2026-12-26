#!/usr/bin/env python3
"""Classify signed four-plane B16 affine-rank9 via block relation code.
Each survivor exact-cover instance has forced local square generators."""
from itertools import permutations,product,combinations,combinations_with_replacement
from collections import Counter
from functools import lru_cache
import json,time
def low(x):return min(x,x^15)
def perm(x,p):return sum((x>>i&1)<<p[i] for i in range(4))
P=[p for p in permutations(range(4)) if p[0]^p[3]==3]
@lru_cache(None)
def canonical(a,b):return min((low(perm(a,p)),low(perm(b,p)))for p in P)
types=sorted({canonical(a,b) for a,b in product(range(8),repeat=2)})
# GL2 basis canonical globally as well as local block permutation.
def basis_types(t):
    return min(tuple(sorted(canonical((a if i==0 else b if i==1 else a^b),(a if j==0 else b if j==1 else a^b))for a,b in t))for i,j in permutations(range(3),2))
def span(rows):
    s={0}
    for r in rows:s|={x^r for x in s}
    return s
def points(t):
    a=sum(x<<(4*i)for i,(x,y) in enumerate(t));b=sum(y<<(4*i)for i,(x,y)in enumerate(t))
    if a.bit_count()%2 or b.bit_count()%2:return
    R=span([15<<(4*i)for i in range(4)]+[a,b])
    if len(R)!=64 or any(r.bit_count()==2 for r in R):return
    x=[];s={0,65535}
    for r in range(1,65535):
        if r in s or any((r&q).bit_count()%2 for q in [15<<(4*i)for i in range(4)]+[a,b]):continue
        x.append(r);s|={z^r for z in s}
        if len(x)==9:break
    assert len(x)==9
    B=[sum((r>>i&1)<<j for j,r in enumerate(x))for i in range(16)]
    assert len(set(B))==16
    return B
def generate():
    totals=Counter();out=[]
    for t in combinations_with_replacement(types,4):
        if t!=basis_types(t):continue
        B=points(t)
        if B is None:continue
        totals['shapes']+=1
        D={x^y for x,y in combinations(B,2)}
        V=[set(B[4*i]^B[4*i+j] for j in (1,2,3))for i in range(4)]
        opts=set()
        for d in [tuple(B[4*i]^B[4*i+3] for i in range(4))]:
            F=frozenset().union(*(v-{h}for v,h in zip(V,d)))
            if set(d)&F:continue
            # forced graph must be four specified 4-cycles.
            if any((B[i]^B[j])in F for i,j in combinations(range(16),2)if i//4!=j//4):continue
            # All forced translates: twice each B and at most once outside.
            ct=Counter(f^b for f in F for b in B)
            if any(ct[b]!=2 for b in B)or any(v>1 and q not in B for q,v in ct.items()):continue
            opts.add(F)
        for F in opts:
            totals['forced options']+=1
            covered=set(b^f for b in B for f in F)
            assert set(B)<=covered
            missing=set(range(512))-covered
            C=[];masks=[]
            for x in range(1,512):
                tr={x^b for b in B}
                if tr<=missing:
                    C.append(x);masks.append(sum(1<<k for k in tr))
            if len(C)<33-len(F)or not missing<=set().union(*(set(b^x for b in B)for x in C)):
                totals['cheap rejects']+=1;continue
            totals['live']+=1
            out.append({'types':t,'B':B,'F':sorted(F),'C':C,'missing':sum(1<<x for x in missing)})
    print('block types',types,'totals',totals,'live size hist',Counter(len(r['C']) for r in out),flush=True)
    return out
if __name__=='__main__':
    t=time.time();out=generate();json.dump(out,open('radius2/agent-signed-fourplanes-marked-r9.json','w'));print('seconds',time.time()-t)
