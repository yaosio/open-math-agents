from itertools import product,combinations
from collections import Counter
B,T=18,31
def valid(a,b,c):
 Q=[]
 for n,j in [(B,0),(T,1)]:
  N=[n+sum((-1)**((u&v).bit_count())*q[j]for v,q in [(1,a),(2,b),(3,c)])for u in range(4)]
  if any(x<0 or x%4 for x in N):return False
  Q += [x//4 for x in N]
 return sum(x*(x-1)//2 for x in Q)>=127 and all(sum(Q[i]*Q[j]for i,j in combinations(range(8),2)if i^j==g)>=128 for g in range(1,8))
for zero in [True,False]:
 V=[(x,y)for x in range(-B,B+1,2)for y in range(-T,T+1,2)if y%4==3 and abs(x)+abs(y)<=13 and abs(x*y)<=46 and (not zero or x%4==2)]
 bad=[];good={}
 for i,a in enumerate(V):
  for j,b in enumerate(V[:i+1]):
   L=[k for k,c in enumerate(V)if valid(a,b,c)]
   good[i,j]=L
   if not L:bad.append((a,b))
 print('zero',zero,'types',len(V),'bad pairs',len(bad),'total',len(good),'loops bad',[a for a,b in bad if a==b])
 print('bad sample',bad[:30])
