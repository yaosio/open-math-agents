"""Independently certify every prime factor used by the complete rank-two
state search for 210. Pratt order certificates make primality exact, not
probable. This remains an ordinary computer proof, not Lean.
"""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from functools import lru_cache
from math import gcd,prod
from sympy import factorint
import json
D=Path(__file__).parent
s=SourceFileLoader('rank',str(D/'rank-two-block-search.py')).load_module();original=s.fac
certs={2:{'factors':[],'base':1}};facts={}
@lru_cache(None)
def prove(p):
 if p==2:return
 assert p>2 and p%2
 f=tuple(sorted((int(q),int(e)) for q,e in factorint(p-1).items()))
 assert prod(q**e for q,e in f)==p-1
 for q,e in f:prove(q)
 for a in range(2,p):
  if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in f):
   certs[p]={'factors':f,'base':a};return
 raise AssertionError(('no order certificate',p))
@lru_cache(None)
def check(n):
 f=original(n);assert prod(p**e for p,e in f)==n
 for p,e in f:prove(p)
 facts[n]=f;return f
s.fac=check
result=s.search(210);assert result['status']=='no rank-two paid block path'
# Verify certificates again without relying on factorint primality claims.
verified={2}
for p in sorted(certs):
 if p==2:continue
 f=certs[p]['factors'];a=certs[p]['base']
 assert all(q in verified and e>0 for q,e in f)
 assert prod(q**e for q,e in f)==p-1
 assert pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in f)
 verified.add(p)
assert all(prod(p**e for p,e in f)==n and all(p in verified for p,e in f) for n,f in facts.items())
(D/'rank-two-210-cert.json').write_text(json.dumps({'result':result,'prime_certificates':certs,'factorizations':facts},sort_keys=True))
print(result,'certified factorizations',len(facts),'primes',len(certs))
