"""Two reversed orders with mandatory used-variable effect rows; exact
partition of disjoint auxiliary row events conditioned on both hard rows."""
from fractions import Fraction
from pathlib import Path
F=730
from math import comb
from functools import lru_cache
# All seven positive rows nonempty, every zero-goal negative row nonempty.
# If any desired positive literal is unreachable, the graph is in the
# hard-edge failure union and can be subtracted when all required rows exist.
@lru_cache(None)
def ff(k):
 if not k:return Fraction(1)
 return 1-sum(comb(k,j)*ff(j)*Fraction(2**(6-j)-1,729)**(k-j)for j in range(k))
def unreach(w):
 z=0
 for j in range(7):
  count=comb(7,j)-(comb(7-w,j-w)if j>=w else 0)
  z+=count*ff(j)*Fraction(2**(6-j)-1,729)**(7-j)
 return z*Fraction(729,730)**(14-w)
for budget,L,goals in ((0,9,(5,)),(1,15,(1,3))):
 # q[status][m] counts probability of failed selected helper with mandatory
 # row restrictions. Status 0 both, 1 one (either sign, symmetric).
 base=[Fraction((729**2 if s==0 else 729*730)-666**2,F**2)for s in range(2)]
 q=[[base[s]]for s in range(2)]
 for l in Path('short-detour-adaptive-table.txt').read_text().splitlines():
  bb,s,m,num,den=map(int,l.split()[:5])
  if bb==budget and s<2:
   assert len(q[s])==m
   q[s].append(Fraction(num,den))
 assert all(len(x)==6 for x in q)
 @lru_cache(None)
 def part(status,m):
  if not status:return Fraction(1)
  return min(q[status[0]][j]*part(status[1:],m-j)for j in range(m+1))
 for goal in goals:
  o=7-goal
  status=[0]*o+[1]*(goal-1)
  single=sum(part(tuple(sorted(status[i]for i in range(6)if S>>i&1)),6-S.bit_count())for S in range(1,64))/F
  same=sum(comb(o,k)*part((0,)*k,6-k)for k in range(1,o+1))/F
  pair=Fraction(0)
  if goal>=2:
   status=[0]*o+[1]*(goal-2)
   def cost(a,s):
    S=a&s;return part(tuple(sorted(status[i]for i in range(5)if S>>i&1)),s.bit_count()-S.bit_count())
   for a in range(32):
    for b in range(32):
     p=min(cost(a,s)*cost(b,31^s)for s in range(32))
     pair+=(1 if a==0 else 2)*(1 if b==0 else 2)*p
   pair/=F**2
  upper=min(goal*single,goal*same+goal*(goal-1)*pair);qfinal=upper-unreach(goal)
  print('goal',goal,'single',float(single),'same',float(same),'pair',float(pair),'upper before unreach',float(upper),'unreach subtraction',float(unreach(goal)),'final remaining upper',float(qfinal),qfinal,flush=True)
