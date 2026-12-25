"""Independent analytic pair intersections and actual graph BFS controls."""
exec(open('controllable_six.py').read().split('# Pairwise inclusion-exclusion')[0])
from random import Random
from collections import deque
def avoid(e,R):
 return prod(3-((R>>(2*i)&3).bit_count())for i in range(n)if i!=e//2)
def n_one(e,R):return F if not R else F-avoid(e,R)
def n_both(e,A,B):
 if not A:return n_one(e,B)
 if not B:return n_one(e,A)
 return F-avoid(e,A)-avoid(e,B)+avoid(e,A|B)
one=sum(prod(n_one(e,R[e])for e in range(2*n))for R in events)
pair=sum(prod(n_both(e,A[e],B[e])for e in range(2*n))for A,B in combinations(events,2))
assert one-pair==3594620030231516219018137284541002200460
for A,B in combinations(events,2):
 for e in range(2*n):assert n_both(e,A[e],B[e])==sum(1 for g in guards[e]if (not A[e]or g&A[e])and(not B[e]or g&B[e]))
print('PASS all 861 pairwise intersections independently by analytic avoidance formula')
r=Random(741);cases=0;checks=0;maxd=0
for R in events:
 held=next(i for i in range(n)if not R[2*i]and not R[2*i+1])
 for _ in range(3):
  A=[r.choice([g for g in gs if not req or g&req])for gs,req in zip(guards,R)]
  N=1<<n;G=[]
  for x in range(N):
   truth=sum(1<<(2*i+(x>>i&1))for i in range(n))
   G.append([x^(1<<i)for i in range(n)if A[2*i+1-(x>>i&1)]&truth])
  for s in range(N):
   D={s:0};Q=deque([s])
   while Q:
    x=Q.popleft()
    for y in G[x]:
     if y not in D:D[y]=D[x]+1;Q.append(y)
   assert all((x in D)for x in range(N)if (s^x)>>held&1==0)
   assert max(D.values())<=46
   maxd=max(maxd,max(D.values()));checks+=len(D)
  cases+=1
print('PASS',cases,'actual 7-bit graphs;',checks,'reachable endpoint pairs; observed max',maxd)
