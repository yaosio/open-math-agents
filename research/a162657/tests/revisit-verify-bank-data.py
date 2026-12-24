"""Independent exact verifier of positive bank certificates.
No factoring library, bounded witness search, or giant geometric sum.
For a prime r, compute v_r(G_u(L)) by modular exponentiation:
r^t divides G_u(L) iff u^L=1 mod r^t(u-1).
"""
import csv, math
from pathlib import Path
P=Path(__file__).resolve().parent
def rows(name):
    return list(csv.DictReader((P/name).open()))
def prime(r):
    return r>=2 and all(r%i for i in range(2,math.isqrt(r)+1))
def v(r,n):
    assert n>0
    t=0
    while n%r==0:t+=1;n//=r
    return t
def vg(r,u,L):
    assert L>0 and u>=2 and prime(r)
    if u%r==0:return 0
    t=0;mod=(u-1)*r
    while pow(u,L,mod)==1:
        t+=1;mod*=r
    return t
def key(r):
    return tuple(int(r[k]) for k in ('p','q','k','l'))
targets={key(r):r for r in rows('revisit-high-carry-data.csv')}
seen=set()
for name in ('neutral-forest','alternate-base','amplifier'):
    rr=rows('revisit-'+name+'-data.csv')
    for r in rr:
        k=key(r);assert k not in seen;seen.add(k)
        p,q,_,_=k;T=targets[k]
        a,b=int(T['a']),int(T['b'])
        if r['direction']=='p->q':p,q,a,b=q,p,b,a
        R=list(map(int,r['forest'].split(';'))) if r['forest'] else []
        assert len(R)==len(set(R))==int(r['forest_rank'])
        assert all(prime(t) and t not in (2,p,q) for t in R)
        assert all((t+1)%q for t in R)
        F=lambda t:vg(t,q,b+1)
        stock=lambda t:F(t)+sum(v(t,h+1) for h in R)
        assert all(stock(t)>=1 for t in R)
        J=sum(v(p,h+1) for h in R)
        if name=='alternate-base':
            s,L=int(r['helper_base']),int(r['helper_length'])
            assert prime(s) and s not in R+[p,q]
            Z=stock(s)
        else:
            s,L=2,int(r['binary_length']);Z=stock(2)
        if name=='amplifier':
            h,d=int(r['helper_base']),int(r['increment'])
            assert h in R and d>0 and d%2==0 and stock(h)>=1+d
            assert vg(q,h,d+2)==0
            J+=vg(p,h,d+2)-vg(p,h,2)
            Z+=vg(2,h,d+2)-vg(2,h,2)
        assert L-1<=Z
        assert vg(q,s,L)==0
        assert vg(q,p,a+F(p)+J+vg(p,s,L)+1)==0
        assert J==int(r['receiver_credit'])
        assert Z==int(r['base_budget' if name=='alternate-base' else 'binary_budget'])
    print(name,len(rr),'verified')
print('total independently verified',len(seen))
