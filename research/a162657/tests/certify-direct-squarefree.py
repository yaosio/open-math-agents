"""Exact factorization and recursive Pratt certificates for the
j<=32 directly funded squarefree two-helper subclass. The Lean
PreciseTwoDirectBudget.hard_shift theorem supplies the true cutoff.
Incomplete certificates leave the decision incomplete."""
import json,signal,math
from pathlib import Path
from sympy import factorint
from functools import lru_cache
D=Path(__file__).parent
data=json.loads((D/'direct-squarefree-17101-factors.json').read_text())
cert={};verified=set();incomplete=set()
class Stop(Exception):pass
signal.signal(signal.SIGALRM,lambda *_:(_ for _ in ()).throw(Stop()))
@lru_cache(None)
def prove(p):
 if p<10000:
  assert p>=2 and all(p%d for d in range(2,math.isqrt(p)+1)),p
  verified.add(p);return
 f={int(q):int(e) for q,e in factorint(p-1).items()}
 assert math.prod(q**e for q,e in f.items())==p-1
 for q in f:prove(q)
 for a in range(2,10000):
  if pow(a,p-1,p)==1 and all(math.gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in f):
   cert[p]={'factors':f,'base':a};verified.add(p);return
 raise AssertionError(p)
closed=[]
for row in data:
 j=row['j']
 if j>32:continue
 f={int(p):int(e) for p,e in row['factors'].items()}
 assert math.prod(p**e for p,e in f.items())==row['N']
 try:
  signal.alarm(8)
  for p in f:prove(p)
 except Stop:
  incomplete.add(j);print('cert incomplete',j,flush=True);continue
 finally:signal.alarm(0)
 roots=[p for p in f if p not in (17,101) and (p+1)%101]
 def val17(z):
  j=0
  while z%17==0:z//=17;j+=1
  return j
 for a in roots:
  for b in roots:
   if a<b:assert val17(a+1)+val17(b+1)!=j,(j,a,b)
 closed.append(j);print('certified shift',j,flush=True)
expected=[j for j in range(33) if (10+j)%10]
assert set(closed)|incomplete==set(expected)
out={'closed':closed,'incomplete':sorted(incomplete),'checked_primes':len(verified),'certificates':cert,'small_primes':sorted(p for p in verified if p<10000)}
(D/'direct-squarefree-17101-pratt.json').write_text(json.dumps(out,sort_keys=True))
print('closed',len(closed),'incomplete',sorted(incomplete),'prime certificates',len(cert),flush=True)
