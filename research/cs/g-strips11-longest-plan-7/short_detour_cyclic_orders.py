"""All w edge-disjoint cyclic Hamming orders must fail if distance>=51.
Union bound over one hard edge per order, with exact conditioning on distinct
main effect rows and disjoint allocation of remaining helper variables."""
exec(open('short_detour_multistar_count.py').read().split('for budget,L in ((0,9)')[0])
from collections import Counter
from functools import lru_cache
from itertools import product
from time import monotonic
for w,budget,L in ((1,1,15),(3,1,15),(5,0,9)):
 t=monotonic();q=[q0]+[min(qstar(t,budget)for t in parts(m))for m in range(1,6)]
 @lru_cache(None)
 def b(k,m):
  if k==0:return F**(2*m)
  x=min(prod(q[i]for i in c)for c in comps(m-k,k));y=x*F**(2*m);assert y.denominator==1;return y.numerator
 # canonical quotient of a list of hard edges by its distinct effect rows.
 paths=[]
 for s in range(w):
  order=[(s+j)%w for j in range(w)];u=0;edges=[]
  for i in order:edges.append((i,u));u|=1<<i
  paths.append(edges)
 sig=Counter()
 for es in product(*paths):
  by={}
  for i,u in es:by.setdefault(i,[]).append(u)
  R=sorted(by);H=[i for i in range(7)if i not in by];r=len(H)
  qsig=[]
  for i,U in by.items():
   diff=0
   for u in U:diff|=u^U[0]
   allow=127&~diff&~(1<<i)
   mask=sum(1<<j for j,v in enumerate(H)if allow>>v&1)
   inside=sum(allow>>v&1 for v in R)
   qsig.append((mask,inside))
  sig[tuple(sorted(qsig))]+=1
 print('goal',w,'order edge selections',w**w,'distinct signatures',len(sig),flush=True)
 @lru_cache(None)
 def best_partition(a,U):
  # integer denominator F^(2|U|), including unused helper rows.
  if len(a)==1:return b((a[0]&U).bit_count(),U.bit_count())
  ans=None;s=U
  while True:
   v=b((a[0]&s).bit_count(),s.bit_count())*best_partition(a[1:],U^s)
   if ans is None or v<ans:ans=v
   if not s:break
   s=(s-1)&U
  return ans
 @lru_cache(None)
 def signature_count(s):
  d=len(s);r=7-d;sets=[]
  for H,k in s:
   a=H;v=[]
   while True:
    mult=(1<<k)-(a==0)
    if mult:v.append((a,mult))
    if not a:break
    a=(a-1)&H
   sets.append(v)
  total=0
  for choices in product(*sets):
   a=tuple(sorted(x[0]for x in choices));m=prod(x[1]for x in choices)
   total+=m*best_partition(a,(1<<r)-1)
  return Fraction(total,F**(d+2*r))
 ub=sum(k*signature_count(s)for s,k in sig.items())
 print('weight',w,'cyclic-order upper remaining',float(ub),'exclusion',float(1-ub),'exact remain',ub,'seconds',monotonic()-t,flush=True)
