from importlib.machinery import SourceFileLoader
import random,json,time
from sympy import primerange,isprime
s=SourceFileLoader('s','lts-2300-dec23/revisit-paid-path.py').load_module()
rng=random.Random(162657);cases=[]
# Safe-prime pairs, high carry and opposite parity; do not re-enumerate small integers.
for p in list(primerange(13,300)):
 q=2*p-1
 if not isprime(q):continue
 for a,b in [(p-1,1),(q-2,1),(3,3),(2*p-2,2),(8,5)]:
  if (p**a*q**b).bit_length()<=160:cases.append(('safe-pair',p**a*q**b,p,q,a,b))
# Specific prior hard pair progression a≡8 mod10.
for a in [8,18,28,38,48,58,68,78]:cases.append(('17/101',17**a*101,17,101,a,1))
# Interacting small supports, no arbitrary upper target cutoff.
for _ in range(150):
 P=rng.sample([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47],rng.randint(2,6))
 exps=[rng.randint(1,7) for _ in P];n=1
 for p,e in zip(P,exps):n*=p**e
 if n.bit_length()<=120:cases.append(('mixed',n,P,exps))
# Bound factorization wall-time per target; incomplete does NOT mean counterexample.
for c in cases:
 r=s.find(c[1],3)
 print(json.dumps({'case':c,'status':r['status'],'states':r['states'],'revisits':r.get('revisits'),'path':r.get('path') if r['status']=='witness' and c[0]=='17/101' else None}),flush=True)
