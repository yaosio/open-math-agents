"""Exploit every variable used by a >=51 geodesic: all positive effect rows
must be nonempty, and negative rows for zero-goal bits must be nonempty.
Count repair failures only when selected helper rows meet these conditions."""
exec(open('short_detour_multistar_count.py').read().split('for budget,L in ((0,9)')[0])
from functools import lru_cache
@lru_cache(None)
def star_required(parts,budget):
 groups=[];i=1
 for k in parts:groups.append(tuple(range(i,i+k)));i+=k
 m=sum(parts);codes=[[project(z,g)for g in groups]for z in range(F)]
 totals=[0,0,0]
 for a,A in enumerate(codes):
  for b,B in enumerate(codes):
   if not a and not b:continue
   p=1
   for j,g in enumerate(groups):
    if len(g)==1:p*=f[A[j]][B[j]]
    else:p*=table[A[j]*28+B[j]][budget]
   if a and b:totals[0]+=p
   if b:totals[1]+=p
   if a:totals[2]+=p
 return tuple(Fraction(z,F**(2+2*m))for z in totals)
for budget,L in ((0,9),(1,15)):
 base=[Fraction((729**2 if s==0 else 729*730)-666**2,F**2)for s in range(3)]
 q=[[base[s]]for s in range(3)]
 for m in range(1,6):
  vals=[star_required(t,budget)for t in parts(m)]
  for s in range(3):q[s].append(min(x[s]for x in vals))
 print('limit',L,'required-row star failure table',[[float(x)for x in a]for a in q],flush=True)
 @lru_cache(None)
 def part(status,m):
  if not status:return Fraction(1)
  return min(q[status[0]][j]*part(status[1:],m-j)for j in range(m+1))
 for goal in (1,3,5):
  if goal*L>50:continue
  total=0
  for step in range(goal):
   status=[0]*(7-goal)+[2]*step+[1]*(goal-1-step)
   a=0
   for S in range(1,64):
    st=tuple(sorted(status[i]for i in range(6)if S>>i&1))
    a+=part(st,6-len(st))/F
   total+=a
  print('goal',goal,'single-order with necessary rows bound',float(total),'exclusion',float(1-total),total,flush=True)
