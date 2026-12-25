"""Burnside with coordinate-goal stabilizer AND normalized time reversal."""
from itertools import permutations,product
from math import gcd,factorial,prod
from collections import Counter
from fractions import Fraction
from pathlib import Path
import re
exec(open('count_unrestricted_orbits.py').read().split('# Independent exact')[0])
def mult(p):return factorial(sum(p))//prod(d**k*factorial(k)for d,k in Counter(p).items())
def fix_reverse(p,q):
 # p=goal-one permutation cycles, q=goal-zero cycles.
 allcycles=[(d,1)for d in p]+[(d,0)for d in q];z=1
 for d,b in allcycles:
  ell=2*d if (d*(1-b))%2 else d
  repeat=1 if ell==2*d else 2
  c=0
  for e,h in allcycles:
   g=gcd(e,ell);r=e//g
   if not(h and ell%2 and r%2):c+=g
  # excluded effect variable is one single-variable cycle of pi^ell
  if not(b and ell%2):c-=1
  z*=(3**c+1)**repeat
 return z
def calc(n,w):
 m=factorial(w)*factorial(n-w);a=b=0
 for p in partitions(w):
  for q in partitions(n-w):
   k=mult(p)*mult(q);a+=k*fix(p+q);b+=k*fix_reverse(p,q)
 assert (a+b)%(2*m)==0
 return (a+b)//(2*m),2*m,b
# independent n=2 explicit canonical guard choices
def transform(A,pi,g,rev,n):
 B=[None]*(2*n)
 for e,a in enumerate(A):
  i,s=divmod(e,2);ee=2*pi[i]+(s^((1^(g>>i&1))if rev else 0))
  if a==-1:B[ee]=-1;continue
  b=0
  for p in range(2*n):
   if a>>p&1:
    j,t=divmod(p,2);b|=1<<(2*pi[j]+(t^((g>>j&1)if rev else 0)))
  B[ee]=b
 return tuple(B)
n=2;rows=[[0,1<<(2*(1-i)),1<<(2*(1-i)+1),-1]for i in range(n)for s in range(2)]
allg=list(product(*rows))
for g in range(1<<n):
 P=[p for p in permutations(range(n))if all((g>>i&1)==(g>>p[i]&1)for i in range(n))]
 W=set(min(transform(a,p,g,r,n)for p in P for r in (0,1))for a in allg)
 assert len(W)==calc(n,g.bit_count())[0]
print('PASS direct all 256 two-variable graph/goal orbits with reversal')
L=730**14;logs=Path('controlled-corridor-quadratic.log').read_text();total=remaining=0
for goal,w in [(1,1),(7,3),(31,5),(127,7)]:
 O,m,_=calc(7,w);f=Fraction(re.search(r'goal '+str(goal)+r' affine [0-9.]+ quadratic [0-9.]+ (\d+/\d+)',logs)[1])
 excluded=-(-(f*L).numerator//(f*L).denominator);oe=(excluded+m-1)//m;upper=O-oe
 if w==7:upper=0
 print('goal weight',w,'exact orbits incl reverse',O,'remaining upper',upper,'fraction excluded',float(Fraction(oe,O)))
 total+=O;remaining+=upper
print('combined all odd goals including reversal',total,'remaining upper',remaining,'fraction upper',float(Fraction(remaining,total)))
