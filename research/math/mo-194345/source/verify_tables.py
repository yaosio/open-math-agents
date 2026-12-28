"""Independent exact marginal and moment checks for every coefficient table.
No use of the cut recurrence, canonizer or packed polynomial arithmetic.
"""
import csv, sys
from math import comb
from collections import Counter
from itertools import combinations
from pathlib import Path

def C(n,k): return comb(n,k) if 0<=k<=n else 0

def read(path):
    out={}
    with open(path) as f:
        for r in csv.DictReader(f):
            et=(int(r['edges']),int(r['odd_triples']));v=int(r['labelled_graphs'])
            assert et not in out and v>0;out[et]=v
    return out

def check(n,tab,prev=None):
    E=C(n,2);T=C(n,3)
    counts=[Counter() for _ in range(4)];by_t=Counter()
    for (e,t),v in tab.items():
        assert 0<=e<=E and 0<=t<=T and (t-e*(n-2))%2==0
        assert tab[E-e,T-t]==v
        counts[0][e]+=v;counts[1][e]+=t*v;counts[2][e]+=t*(t-1)*v;counts[3][e]+=t*(t-1)*(t-2)*v
        by_t[t]+=v
    assert sum(tab.values())==1<<E
    if prev is not None:
        want=Counter()
        for (e,t),v in prev.items():want[e+t]+=v*(1<<(n-1))
        assert by_t==want
    overlap=C(n,2)*(n-2)*(n-3) if n>=3 else 0
    disjoint=T*(T-1)-overlap
    # Three distinct triangles: group by their seven nonempty edge membership types.
    edgeidx={e:i for i,e in enumerate(combinations(range(n),2))}
    tri=[sum(1<<edgeidx[e] for e in combinations(v,2)) for v in combinations(range(n),3)]
    patterns=Counter()
    for i,a in enumerate(tri):
        for j in range(i+1,len(tri)):
            b=tri[j];ab=a&b
            for c in tri[j+1:]:
                abc=ab&c
                # pair overlap counts suffice, because each triangle has 3 edges.
                z=abc.bit_count();p=(ab.bit_count(),(a&c).bit_count(),(b&c).bit_count());p=tuple(sorted(p))
                patterns[p,z]+=6
    assert sum(patterns.values())==T*(T-1)*(T-2)
    polys={}
    for (p,z),num in patterns.items():
        ab,ac,bc=p
        sizes=[3-ab-ac+z,3-ab-bc+z,ab-z,3-ac-bc+z,ac-z,bc-z,z]
        regions=[mask for mask,m in enumerate(sizes,1) for _ in range(m)]
        dist=Counter()
        for x in range(1<<len(regions)):
            s=0
            for i,r in enumerate(regions):
                if x>>i&1:s^=r
            if s==7:dist[x.bit_count()]+=1
        polys[p,z]=(len(regions),dist,num)
    for e in range(E+1):
        assert counts[0][e]==C(E,e)
        assert counts[1][e]==T*(3*C(E-3,e-1)+C(E-3,e-3)) if T else counts[1][e]==0
        d=9*C(E-6,e-2)+6*C(E-6,e-4)+C(E-6,e-6)
        o=C(E-5,e-1)+4*C(E-5,e-2)+2*C(E-5,e-3)+C(E-5,e-5)
        assert counts[2][e]==disjoint*d+overlap*o
        want=sum(num*sum(v*C(E-u,e-k) for k,v in dist.items()) for u,dist,num in polys.values())
        assert counts[3][e]==want
    print(f'n={n}: {len(tab)} coefficients, total={sum(tab.values())}, edge marginals, complement, parity, 1st/2nd/3rd factorial moments PASS; switching marginal={"PASS" if prev is not None else "not tested (no predecessor table)"}; tri-overlap patterns={len(patterns)}')

if __name__=='__main__':
    root=Path(sys.argv[1] if len(sys.argv)>1 else 'oddtri/results')
    last=None
    for n in range(8,15):
        path=root/f'compact-n{n}.csv'
        if not path.exists() or path.stat().st_size==0:break
        t=read(path);check(n,t,last);last=t
