"""Verify powered two-source bank certificates via exact modular valuations."""
from pathlib import Path
from functools import lru_cache
exec((Path(__file__).parent/'revisit-verify-bank-data.py').read_text().split("seen=set()")[0])
prime=lru_cache(None)(prime);vg=lru_cache(None)(vg)
R=rows('revisit-lowcarry-powered-twosource.csv')
for r in R:
 p,q,a,b,x,y,L,s,f=map(int,[r[k] for k in ('p','q','a','b','x','y','binary_length','powered_base','powered_exponent')])
 H=list(map(int,r['bank'].split(';'))) if r['bank'] else []
 assert p<q and prime(p) and prime(q) and p>2
 assert len(H)==len(set(H)) and all(prime(t) and t not in (2,p,q,s) for t in H)
 assert prime(s) and s not in (2,p,q) and f>=2
 N={t:1 for t in H};N[s]=f
 F=lambda t:vg(t,p,x+1)+vg(t,q,y+1)
 sig=lambda t:sum(vg(t,z,k+1) for z,k in N.items())
 assert all(F(t)+vg(t,2,L)+sig(t)>=k for t,k in N.items())
 assert L-1<=F(2)+sig(2)
 assert x-a==vg(p,q,y+1)+vg(p,2,L)+sig(p)
 assert y-b==vg(q,p,x+1)+vg(q,2,L)+sig(q)
print(len(R),'verified')
