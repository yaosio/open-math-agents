"""Verify all final powered-bank certificates independently by exact modular tests."""
from pathlib import Path
exec((Path(__file__).parent/'revisit-verify-bank-data.py').read_text().split("seen=set()")[0])
for name in ('upgraded-cyclic-data','powered-cycle-last'):
    rr=rows('revisit-'+name+'.csv')
    for r in rr:
        p,q,_,_=key(r);T0=targets[key(r)]
        a,b=int(T0['a']),int(T0['b'])
        if r['direction']=='p->q':p,q,a,b=q,p,b,a
        assert prime(p) and prime(q) and p!=q
        B=b+1;K=v(p,B);D=B//p**K
        L=int(r['binary_length']);I=int(r['offset']);E=int(r['extra_layers'])
        S=[]
        for field in ('forest','upgrade_descendants','binary_descendants'):
            if r.get(field):S.extend(map(int,r[field].split(';')))
        assert len(S)==len(set(S)) and all(prime(t) and t not in (2,p,q) for t in S)
        s,d=int(r['upgrade_base']),int(r['increment'])
        assert s in S and d>0
        H={t:1+(d if t==s else 0) for t in S}
        assert I+E<=K and pow(q,D,p)==1 and p%q not in (1,q-1)
        assert max(S,default=1)<=p**(I+1)
        F=lambda t:vg(t,q,B)
        sig=lambda t:sum(vg(t,u,z+1) for u,z in H.items())
        assert all(F(t)+vg(t,2,L)+sig(t)>=z for t,z in H.items())
        assert E+F(2)+sig(2)>=L-1
        assert sig(q)==vg(q,2,L)==0
        assert vg(q,p,a+F(p)+vg(p,2,L)+sig(p)+1)==0
    print(name,len(rr),'verified')
