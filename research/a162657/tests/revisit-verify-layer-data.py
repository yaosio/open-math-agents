"""Independent exact verification of theorem hypotheses for all new layer data."""
from pathlib import Path
# Import only definitions (no rerun of prior dataset verification).
exec((Path(__file__).parent/'revisit-verify-bank-data.py').read_text().split("seen=set()")[0])
seen=set()
for name in ('universal-layer-coverage','pooled-layer-data','binary-descendant-data','cyclic-binary-data','cyclic-expanded-data'):
    if not (P/f'revisit-{name}.csv').exists():continue
    rr=rows('revisit-'+name+'.csv')
    for r in rr:
        k=key(r);assert k not in seen;seen.add(k)
        p,q,_,_=k;T0=targets[k]
        a,b=int(T0['a']),int(T0['b'])
        if r['direction']=='p->q':p,q,a,b=q,p,b,a
        assert prime(p) and prime(q) and p!=q
        B=b+1;K=v(p,B);D=B//p**K
        L=int(r['binary_length'])
        H=list(map(int,r.get('forest','').split(';'))) if r.get('forest') else []
        T=list(map(int,r.get('descendants','').split(';'))) if r.get('descendants') else []
        E=int(r.get('extra_layers',r.get('layer_count',0)));I=int(r.get('offset',0))
        assert not (set(H)&set(T)) and len(set(H+T))==len(H+T)
        assert all(prime(s) and s not in (2,p,q) for s in H+T)
        assert all((s+1)%q for s in H+T)
        assert E+I<=K and pow(q,D,p)==1 and p%q not in (1,q-1)
        assert max(H+T,default=1)<=p**(I+1)
        F=lambda t:vg(t,q,B)
        for s in H:
            assert F(s)+sum(v(s,t+1) for t in H)>=1
        for s in T:
            assert vg(s,2,L)+sum(v(s,t+1) for t in H+T)>=1
        budget=E+F(2)+sum(v(2,t+1) for t in H+T)
        assert budget>=L-1
        credit=F(p)+vg(p,2,L)+sum(v(p,t+1) for t in H+T)
        assert vg(q,2,L)==0 and vg(q,p,a+credit+1)==0
    print(name,len(rr),'verified')
print('total independent layer certificates',len(seen))
