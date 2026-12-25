"""A seed 2-bit directed cycle and recursively controllable variables force a
strongly connected six-bit core. Count exact unions of finite sufficient
families with per-effect guard predicates."""
from itertools import combinations,product
from collections import defaultdict
from fractions import Fraction
from math import prod
import sys,time
n=7;F=730
# All non-tautological guard functions, one sign per other bit, plus unconditional.
guards=[]
for e in range(2*n):
 others=[i for i in range(n)if i!=e//2];g=[]
 for z in product(range(3),repeat=6):
  m=sum(1<<(2*i+q-1)for i,q in zip(others,z)if q)
  g.append(m)
 g.append(-1) # unconditional
 guards.append(g)
def pred_mask(S):return sum(3<<(2*i)for i in S)
def family(a,b,flip,order):
 req=[0]*(2*n)
 # Cycle 00 -> 10 -> 11 -> 01 -> 00, or reverse cycle.
 for e,p in [(2*a+1,2*b),(2*b+1,2*a+1),(2*a,2*b+1),(2*b,2*a)]:
  req[e]=1<<(p^flip)
 S={a,b}
 for c in order[:4]:
  m=pred_mask(S);req[2*c]=req[2*c+1]=m;S.add(c)
 return tuple(req)
def row_count(e,req):return sum(1 for g in guards[e]if not req or g&req)
def count_one(req):return prod(row_count(e,r)for e,r in enumerate(req))
events=[]
for a,b in combinations(range(n),2):
 others=[i for i in range(n)if i not in (a,b)]
 for f in (0,1):
  events.append(family(a,b,f,others))
assert len(set(events))==42
base=F**14
num=count_one(events[0]);assert num==244**4*prod((730-3**(6-k))**2 for k in range(2,6))*730**2
print('one explicit family',num,'all labeled',base,'fraction',float(Fraction(num,base)),flush=True)
# Pairwise inclusion-exclusion lower bound.
def intersection(a,b):
 return prod(sum(1 for g in guards[e]if (not x or g&x)and(not y or g&y))for e,(x,y)in enumerate(zip(a,b)))
pair=sum(intersection(a,b)for a,b in combinations(events,2));lo=len(events)*num-pair
print('42-event Bonferroni lower',lo,'fraction',float(Fraction(lo,base)),flush=True)
# Exact union: classify each effect's guards by satisfied event subset, then
# multiply independent row counts while intersecting compatible event sets.
K=len(events);groups=[]
for e in range(2*n):
 H=defaultdict(int)
 for g in guards[e]:
  s=sum(1<<j for j,R in enumerate(events)if not R[e]or g&R[e])
  if s:H[s]+=1
 groups.append((e,H))
groups.sort(key=lambda z:len(z[1]))
D={(1<<K)-1:1};t=time.monotonic()
for e,H in groups:
 Z=defaultdict(int)
 for a,v in D.items():
  for b,u in H.items():
   if a&b:Z[a&b]+=v*u
 D=Z;print('effect',e,'guard classes',len(H),'intersection states',len(D),'seconds',time.monotonic()-t,flush=True)
 if len(D)>1500000:print('CAP exact union unknown; Bonferroni lower above is exact');exit()
q=sum(D.values());print('EXACT union',q,'fraction',float(Fraction(q,base)),'seconds',time.monotonic()-t,flush=True)
