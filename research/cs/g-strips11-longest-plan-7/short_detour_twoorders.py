"""Two opposite canonical Hamming orders. Exact upper bound on joint hard
edge events using disjoint helper allocation after conditioning on both
target-effect rows. No independence assumed for shared helpers."""
exec(open('short_detour_multistar_count.py').read().split('for budget,L in ((0,9)')[0])
from functools import lru_cache
for budget,L in ((0,9),(1,15)):
 q=[q0]+[min(qstar(t,budget)for t in parts(m))for m in range(1,6)]
 @lru_cache(None)
 def b(k,m):
  if k==0:return Fraction(1)
  return min(prod(q[t]for t in c)for c in comps(m-k,k))
 qsingle=sum(comb(6,k)*b(k,6)for k in range(1,7))/F
 pair=0
 for a in range(32):
  for c in range(32):
   # 0 common selected bits means other target bit is the sole guard;
   # nonzero common selected set can either include or omit that bit.
   p=min(b((a&s).bit_count(),s.bit_count())*b((c&(31^s)).bit_count(),(31^s).bit_count())for s in range(32))
   pair+=(1 if a==0 else 2)*(1 if c==0 else 2)*p
 pair/=F**2
 print('limit',L,'single',float(qsingle),'different-row hard intersection upper',float(pair),pair,flush=True)
 for goal in (1,3,5):
  if goal*L>50:continue
  outside=7-goal
  same=sum(comb(outside,k)*b(k,6)for k in range(1,outside+1))/F
  ub=min(goal*qsingle,goal*same+goal*(goal-1)*pair)
  print('goal',goal,'same-row intersection',float(same),'two-order upper remaining',float(ub),'exclusion',float(1-ub),1-ub,flush=True)
