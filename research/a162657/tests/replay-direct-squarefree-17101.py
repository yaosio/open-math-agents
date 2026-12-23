"""Independent verification of saved Pratt proofs and exhaustive
squarefree helper pairs in the exactly bounded subclass. No SymPy."""
import json,math
from pathlib import Path
from functools import lru_cache
D=Path(__file__).parent
records=json.loads((D/'direct-squarefree-17101-factors.json').read_text())
certs=json.loads((D/'direct-squarefree-17101-pratt.json').read_text())
@lru_cache(None)
def prime(p):
 if p<10000:
  assert p>=2 and all(p%d for d in range(2,math.isqrt(p)+1));return
 c=certs['certificates'][str(p)]
 f={int(q):int(e) for q,e in c['factors'].items()}
 assert math.prod(q**e for q,e in f.items())==p-1
 for q in f:prime(q)
 a=c['base']
 assert pow(a,p-1,p)==1 and all(math.gcd(pow(a,(p-1)//q,p)-1,p)==1 for q in f)
def val(p,n):
 e=0
 while n%p==0:n//=p;e+=1
 return e
closed=set();pairs=0
for row in records:
 j=row['j']
 if j>32:continue
 L=10+j;G=(17**L-1)//16
 assert G%101 and row['N']==6*G
 f={int(p):int(e) for p,e in row['factors'].items()}
 assert math.prod(p**e for p,e in f.items())==6*G
 for p in f:prime(p)
 roots=[p for p in f if p not in (17,101) and (p+1)%101]
 for a in roots:
  for b in roots:
   if a<b:
    pairs+=1
    assert val(17,a+1)+val(17,b+1)!=j
 closed.add(j)
assert closed=={j for j in range(33) if ((17**(10+j)-1)//16)%101}
print('Exact independent replay:',len(closed),'shifts,',pairs,'pairs,',prime.cache_info().currsize,'verified primes; no direct squarefree pair')
