from itertools import combinations
from collections import Counter
import time
def d(a,b):return (a^b).bit_count()
def proj(w,i):return (w&((1<<i)-1))|((w>>(i+1))<<i)
def maxclique(pool):
 if not pool:return 0
 best=0
 def rec(c,n):
  nonlocal best
  best=max(best,n)
  while n+len(c)>best:
   x=c[0];c=c[1:];rec([y for y in c if d(x,y)>=3],n+1)
 rec(pool,0);return best
for k in range(4,9):
 hist=Counter();maxima=Counter();count=0;t=time.monotonic()
 def rec(C,P):
  global count
  if len(C)==k:
   count+=1;caps=[]
   for i in range(6):
    p=[proj(x,i) for x in C];pool=[x for x in range(32) if all(d(x,y)>=2 for y in p)]
    cap=maxclique(pool);hist[(len(pool),cap)]+=1;caps.append(cap)
   maxima[tuple(sorted(caps))]+=1
   return
  while len(C)+len(P)>=k:
   x=P[0];P=P[1:];rec(C+[x],[y for y in P if d(x,y)>=3])
 rec([0],[x for x in range(64) if x.bit_count()>=3])
 print(k,'normalized',count,'neighbor caps',hist,'profiles',maxima,'seconds',time.monotonic()-t,flush=True)
