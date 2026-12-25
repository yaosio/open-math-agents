"""7/9/15-move repair using stars of selected false target guards with
disjoint auxiliary groups of size1 or2. Conditional on selected helper's
two full rows, group repair failures are independent, exact table counts."""
exec(open('short_detour_star_count.py').read().split('acc=[0]*6')[0])
from pathlib import Path
table=[tuple(map(int,l.split()))for l in Path('short-detour-twoaux-table.txt').read_text().splitlines()]
assert len(table)==28**2
# j row guard on i at d[0], five auxiliaries at positions1..5.
def project(z,aux):
 if z==729:return 3**(1+len(aux))
 d=[z//3**s%3 for s in range(6)]
 if any(d[s]==1 for s in range(1,6)if s not in aux):return 3**(1+len(aux))
 # local codes: for one aux target digit LOW; for two aux target digit HIGH.
 if len(aux)==1:return d[0]+3*d[aux[0]]
 return d[aux[0]]+3*d[aux[1]]+9*d[0]
def parts(m):
 for k in range(m//2+1):yield (2,)*k+(1,)*(m-2*k)
q0=1-Fraction(666,F)**2
from functools import lru_cache
@lru_cache(None)
def qstar(parts,budget):
 groups=[];i=1
 for k in parts:groups.append(tuple(range(i,i+k)));i+=k
 m=sum(parts);codes=[[project(z,g)for g in groups]for z in range(F)]
 total=0
 for a,b in product(codes,repeat=2):
  p=1
  for j,g in enumerate(groups):
   if len(g)==1:p*=f[a[j]][b[j]]
   else:p*=table[a[j]*28+b[j]][budget]
  total+=p
 return Fraction(total,F**(2+2*m))
def comps(n,k):
 if k==1:yield(n,);return
 for j in range(n+1):
  for t in comps(n-j,k-1):yield(j,)+t
for budget,L in ((0,9),(1,15)):
 q=[q0]
 for m in range(1,6):
  val,t=min((qstar(t,budget),t)for t in parts(m));q.append(val);print('repair limit',L,'aux',m,'partition',t,'failure',float(val))
 bound=0
 for k in range(1,7):
  val,t=min((prod(q[m]for m in t),t)for t in comps(6-k,k));bound+=comb(6,k)*val/F
 # comps defined below via standalone if not present
 print('edge bound',L,bound,float(bound))
 for goal in (1,3,5):
  if L*goal<=50:print('goal',goal,'exclusion',float(1-goal*bound),1-goal*bound)
