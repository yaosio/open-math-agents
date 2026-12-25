"""Combine shared/adaptive single-selected stars and multiple-selected local
groups. All groups use disjoint variables, so their full effect rows are
independent conditional on the target row(s)."""
from fractions import Fraction
from pathlib import Path
from math import comb,prod
from itertools import product,combinations
from functools import lru_cache
F=730
exec(Path('short_detour_star_count.py').read_text().split('acc=[0]*6')[0])
# Independently enumerate all 4-row local graphs for 2 selected bits.
p2=[0]*16
for r in product(range(10),repeat=4):
 if reach(r,0,False)&reach(r,1,True)&0b1110:continue
 for req in range(16):
  p2[req]+=prod(weights[x]-int(x==0 and req>>i&1)for i,x in enumerate(r))
# h3 table: budget, selected count, mandatory row mask, exact count.
p3={(q,r,req):v for q,r,req,v in (map(int,l.split())for l in Path('short-detour-multi-selected-table.txt').read_text().splitlines())}
assert len(p3)==2*3*64
@lru_cache(None)
def reqs(st):
 return [sum(a<<(2*i)for i,a in enumerate(m))for m in product(*[(3,)if t==0 else (1,2)for t in st])]
def one(q,st,m):
 b=Fraction((729**2 if st==0 else 729*730)-666**2,F**2)
 if m==0:return b
 return tab[q,st,m]
def group(q,st,m):
 k=len(st);h=k+m
 if k==1:return one(q,st[0],m)
 if h==2:return Fraction(max(p2[r]for r in reqs(st)),F**4)
 if h==3:return Fraction(max(p3[q,k,r]for r in reqs(st)),F**6)
 return Fraction(1)
tab={}
for f in ('short-detour-adaptive-table.txt','short-detour-shared-star-table.txt'):
 for l in Path(f).read_text().splitlines():
  q,s,m,num,den=map(int,l.split()[:5]);k=q,s,m;tab[k]=min(tab.get(k,Fraction(1)),Fraction(num,den))
# Check h3 counts reproduce exact previous single-selected m2 bound.
# Required mask 3 is both selected rows required; 1/2 one.
for q in range(2):
 for s,req in ((0,3),(1,2),(2,1)):
  val=Fraction(p3[q,1,req],F**6)
  assert val==tab[q,s,2],(q,s,val,tab[q,s,2])
print('All six prior exact one-selected mandatory-row counts reproduced')
@lru_cache(None)
def part(q,st,m):
 if not st:return Fraction(1)
 best=Fraction(1)
 for k in range(1,min(3,len(st))+1):
  for ids in combinations(range(1,len(st)),k-1):
   S=(0,)+ids;sel=tuple(st[i]for i in S);left=tuple(x for i,x in enumerate(st)if i not in S)
   for j in range(min(m,3-k)+1 if k>1 else m+1):
    best=min(best,group(q,sel,j)*part(q,left,m-j))
 return best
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
 for goal in goals:
  o=7-goal;status=[0]*o+[1]*(goal-1)
  single=sum(part(budget,tuple(sorted(status[i]for i in range(6)if S>>i&1)),6-S.bit_count())for S in range(1,64))/F
  same=sum(comb(o,k)*part(budget,(0,)*k,6-k)for k in range(1,o+1))/F
  pair=Fraction(0)
  if goal>=2:
   status=[0]*o+[1]*(goal-2)
   def cost(a,s):
    S=a&s;return part(budget,tuple(sorted(status[i]for i in range(5)if S>>i&1)),s.bit_count()-S.bit_count())
   for a in range(32):
    for b in range(32):
     p=min(cost(a,s)*cost(b,31^s)for s in range(32))
     pair+=(1 if a==0 else 2)*(1 if b==0 else 2)*p
   pair/=F**2
  upper=min(goal*single,goal*same+goal*(goal-1)*pair);qfinal=upper-unreach(goal)
  print('goal',goal,'single',float(single),'same',float(same),'pair',float(pair),'upper before unreach',float(upper),'unreach subtraction',float(unreach(goal)),'final remaining upper',float(qfinal),qfinal,flush=True)
