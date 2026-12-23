"""Exact ordinary certificate replay of complete tight rank-two block search.
Every factored integer is checked as a product, every prime is verified
by trial division for small p or recursive full p−1 Pratt order proofs.
No primality claim relies on probable-prime tests. A timeout is INCOMPLETE.
"""
from pathlib import Path
from importlib.machinery import SourceFileLoader
from math import gcd,prod,isqrt
from functools import lru_cache
from sympy import factorint
import hashlib,json,sys,time,gzip
D=Path(__file__).parent
s=SourceFileLoader('tight',str(D/'tight-rank-two-search.py')).load_module();old=s.fac
cert={};checked={2};summary={'factorizations_checked':0,'max_input_bits':0,'max_prime_bits':0};digest=hashlib.sha256()
@lru_cache(None)
def prove(p):
 if p<10000:
  assert p>=2 and all(p%d for d in range(2,isqrt(p)+1));checked.add(p);return
 f=tuple(sorted((int(q),int(e)) for q,e in factorint(p-1).items()))
 assert prod(q**e for q,e in f)==p-1
 for q,e in f:prove(q)
 for a in range(2,p):
  if pow(a,p-1,p)==1 and all(gcd(pow(a,(p-1)//q,p)-1,p)==1 for q,e in f):
   cert[p]={'factors':f,'base':a};checked.add(p);return
 raise AssertionError(('no order certificate',p))
@lru_cache(maxsize=200000)
def cf(n):
 f=old(n);assert prod(p**e for p,e in f)==n
 for p,e in f:prove(p)
 summary['factorizations_checked']+=1;summary['max_input_bits']=max(n.bit_length(),summary['max_input_bits']);summary['max_prime_bits']=max(summary['max_prime_bits'],max((p.bit_length() for p,e in f),default=0));digest.update((str(n)+':'+str(f)+'\n').encode());return f
s.fac=cf
n=int(sys.argv[1]) if len(sys.argv)>1 else 17**8*101
start=time.monotonic();result=s.search(n,seconds=600);summary.update({'result':result,'checked_primes':len(checked),'pratt_certificates':len(cert),'factorization_stream_sha256':digest.hexdigest(),'seconds':round(time.monotonic()-start,2)})
(D/f'tight-certified-{n}-summary.json').write_text(json.dumps(summary,sort_keys=True,indent=2)+'\n')
with gzip.open(D/f'tight-certified-{n}-pratt.json.gz','wt') as f:json.dump({'certificates':cert,'small_primes':sorted(p for p in checked if p<10000)},f,sort_keys=True)
print(summary,flush=True)
