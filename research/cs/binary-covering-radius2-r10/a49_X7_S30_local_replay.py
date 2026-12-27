"""Final exact check of root simplex local convolution for all retained quotient profiles."""
from itertools import combinations
from collections import Counter
import re
X={1<<i for i in range(7)}
E=[i for i in range(128)if i.bit_count() in (3,5,7)]
def candidates(n):
 return combinations(E,n)
def check(B,T,rows):
 q=len(B);e0=sum(B[j]*T[j]for j in range(q))-64
 valid=0;best=1000;tries=0
 # Force columns that every allowed row includes; root extras ≤3 in the observed profiles.
 for b in candidates(B[0]-7):
  if any(not any(sum(x>>j&1 for x in b)==u for u,v in rows)for j in range(7)):continue
  for t in candidates(T[0]-7):
   if set(b)&set(t):continue
   if any((sum(x>>j&1 for x in b),sum(x>>j&1 for x in t))not in rows for j in range(7)):continue
   c=Counter(u^v for u in X|set(b)for v in X|set(t));tries+=1
   e=sum(max(0,v-1)for v in c.values());best=min(best,e)
   if e<=e0:valid+=1
 return e0,tries,best,valid
seen=set()
for l in open('a49-X7-S30-histfit.log'):
 if not l.startswith('KEEP'):continue
 k,b,t,r=re.match(r'KEEP (\d+) B ([\d,]+) T ([\d,]+) rows (.*)',l).groups()
 B=tuple(map(int,b.strip(',').split(',')));T=tuple(map(int,t.strip(',').split(',')));rows=frozenset(tuple(map(int,x.split(':')))for x in r.split())
 if (B,T,rows)in seen:continue
 seen.add((B,T,rows));e,n,best,valid=check(B,T,rows)
 print(B[0],T[0],sorted(rows),'e0',e,'placements',n,'min e',best,'valid',valid)
 assert valid==0
assert len(seen)==8,len(seen)
print('PASS')
