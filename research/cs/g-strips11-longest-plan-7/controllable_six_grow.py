"""Remove arbitrary extension order; exact closure-size recurrence and rigorous
Bonferroni lower bound on any directed-cycle seed. Subtract all failed growth."""
exec(open('controllable_six.py').read().split('# Pairwise inclusion-exclusion')[0])
from math import comb
import time
# Seed event only (no extension conditions).
seeds=[]
for a,b in combinations(range(n),2):
 for f in (0,1):
  R=[0]*(2*n)
  for e,p in [(2*a+1,2*b),(2*b+1,2*a+1),(2*a,2*b+1),(2*b,2*a)]:R[e]=1<<(p^f)
  seeds.append(tuple(R))
prob={k:Fraction(F-3**(6-k),F)**2 for k in range(2,7)}
# f(k) = probability closure inside k given the same already controlled seed.
f={2:Fraction(1)}
for k in range(3,8):f[k]=1-sum(comb(k-2,j-2)*f[j]*(1-prob[j])**(k-j)for j in range(2,k))
fail=sum(comb(5,j-2)*f[j]*(1-prob[j])**(7-j)for j in range(2,6))
print('failure to grow to6 conditional on a seed',fail,'fraction',float(fail))
seedp=Fraction(244,F)**4;penalty=len(seeds)*seedp*fail
print('subtract union-bound seed growth failures',float(penalty))
M=[tuple(sum(1<<i for i,g in enumerate(guards[e])if not R[e]or g&R[e])for e in range(2*n))for R in seeds]
K=int(sys.argv[1])if len(sys.argv)>1 else 4
S=[0]*(K+1);t=time.monotonic()
def rec(start,depth,mask):
 for j in range(start,len(M)):
  v=tuple(a&b for a,b in zip(mask,M[j]))
  if not all(v):continue
  S[depth]+=prod(z.bit_count()for z in v)
  if depth<K:rec(j+1,depth+1,v)
rec(0,1,((1<<F)-1,)*(2*n))
z=0
for i in range(1,K+1):
 z+=S[i]*(1 if i%2 else -1)
 b=Fraction(z,base)
 print(i,'seed union',('upper'if i%2 else'lower'),float(b),'after subtracting failures',float(b-penalty),'exact',b-penalty,flush=True)
print('seconds',time.monotonic()-t)
