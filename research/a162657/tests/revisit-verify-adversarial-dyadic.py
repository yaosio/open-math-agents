"""Verify exact two-source bank valuations, without factorization libraries."""
from pathlib import Path
from functools import lru_cache
exec((Path(__file__).parent/'revisit-verify-bank-data.py').read_text().split("seen=set()")[0])
prime=lru_cache(None)(prime);vg=lru_cache(None)(vg)
R=rows('revisit-adversarial-dyadic-stock.csv')
for r in R:
 p,q,a,b,x,y,L=map(int,[r[k] for k in ('p','q','a','b','x','y','binary_length')])
 H=list(map(int,r['bank'].split(';'))) if r['bank'] else []
 assert p<q and prime(p) and prime(q) and p>2
 assert len(H)==len(set(H)) and all(prime(t) and t not in (2,p,q) for t in H)
 F=lambda t:vg(t,p,x+1)+vg(t,q,y+1)
 assert all(F(t)+vg(t,2,L)+sum(v(t,s+1) for s in H)>=1 for t in H)
 assert L-1<=F(2)+sum(v(2,s+1) for s in H)
 assert x-a==vg(p,q,y+1)+vg(p,2,L)+sum(v(p,s+1) for s in H)
 assert y-b==vg(q,p,x+1)+vg(q,2,L)+sum(v(q,s+1) for s in H)
print(len(R),'verified')
