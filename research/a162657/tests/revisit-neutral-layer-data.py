"""Test q-neutral primitive prime existence in odd/negative layers.
Complete factorization only for positive/negative claims; partial
factorization entries remain unresolved. Prime bases and exponent
choices deliberately small enough that exact factors often practical."""
from sympy import primerange,factorint,isprime
from math import isqrt
import collections,csv,time
rows=[]
for q in primerange(3,101):
 for p in primerange(3,20):
  if p==q:continue
  for j in (1,2):
   k=p**j;h=p**(j-1)
   for sign in (1,-1):
    top=q**k-sign;bot=q**h-sign
    C=top//bot
    if C.bit_length()>180:continue
    try:f=factorint(C,limit=10000)
    except ValueError:
     f={C:1}
    full=all(isprime(r) for r in f)
    # r != p,2 => exact order p^j or 2*p^j, by primitive-layer lemma
    R=[int(r) for r in f if r not in (2,p) and isprime(r)]
    quiet=[r for r in R if (r+1)%q]
    status='quiet' if quiet else 'no_quiet' if full else 'unknown'
    rows.append((q,p,j,sign,C.bit_length(),status,','.join(map(str,R))))
with open('revisit-neutral-layer-data.csv','w',newline='') as f:
 w=csv.writer(f);w.writerow(['q','p','j','sign_minus_or_plus','bits','status','primitive_factors']);w.writerows(rows)
print(collections.Counter((r[0]%4,r[3],r[5]) for r in rows))
print('negative counterexamples', [r for r in rows if r[5]=='no_quiet'][:30])
