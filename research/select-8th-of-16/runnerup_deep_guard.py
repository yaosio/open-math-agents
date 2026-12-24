"""Recursive minimax guard using projection bounds as oracle.
A rejection is only for the specified opening, not global 29.
Use limited depth first; report surviving moves explicitly."""
from runnerup_guard import guard,runner
from projection_bound import reduce,below,add,solved
from functools import lru_cache
import time,collections
cnt=collections.Counter()
@lru_cache(maxsize=100000)
def rejected(P,k,b,depth):
 P,k=reduce(P,k);cnt['nodes']+=1
 if solved(P,k):return False
 if b<=0:return True
 res,why=guard(P,k,b,4)
 if res:cnt['guard:'+why[0]]+=1;return True
 if depth<=0:return False
 B=below(P);n=len(P)
 for x in range(n):
  for y in range(x+1,n):
   if (P[x]|B[x])>>y&1:continue
   A=add(P,x,y);Z=add(P,y,x)
   if rejected(A,k,b-1,depth-1):continue
   if rejected(Z,k,b-1,depth-1):continue
   return False
 return True
if __name__=='__main__':
 P,k=reduce(runner(False),8)
 t=time.time()
 for x,y in ((0,2),(0,8),(2,8)):
  print('move',x,y,flush=True)
  for d in (1,2,3):
   A=rejected(add(P,x,y),k,12,d)
   Z=rejected(add(P,y,x),k,12,d)
   print('horizon',d,'rejects children',A,Z,'counts',dict(cnt),'elapsed',round(time.time()-t,2),flush=True)
   if A or Z:break
