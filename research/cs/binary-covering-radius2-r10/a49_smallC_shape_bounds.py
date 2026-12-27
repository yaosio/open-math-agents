"""For a TS high shift, Y=S∩(T+c), D(Y) minus other exceptional shifts lies in B+c.
Exact normalized Y-shape graph lower bounds on shared B/T pair rectangles."""
from itertools import combinations
from collections import Counter,defaultdict
from functools import lru_cache
import time,json
@lru_cache(None)
def graphstats(n,L):
 out=Counter();mins=10**10;remaining=[];total=0;feas=0
 def gen(Y,k):
  nonlocal total,feas,mins
  if len(Y)==n:
   total+=1
   M=Counter(a^b for a,b in combinations(Y,2));D=sorted(M)
   if len(D)>18+L:return
   feas+=1
   de=[sum(M[x^y]for y in D if y!=x)for x in D];E=sum(de)//2
   lb=E-sum(sorted(de,reverse=True)[:L]);mins=min(mins,lb)
   out[(len(D),E,tuple(sorted(de)))]+=1
   if lb<=50:remaining.append((Y[:],D,de,E,lb))
   return
  for x in range(1,1<<k):
   if x not in Y:gen(Y+[x],k)
  gen(Y+[1<<k],k+1)
 gen([0],0)
 return total,feas,mins,out,remaining
if __name__=='__main__':
 for n,Ls in [(7,range(1,7)),(9,range(3,6)),(5,range(1,8))]:
  for L in Ls:
   t=time.monotonic();a,b,c,st,r=graphstats(n,L);print(n,L,'total',a,'feasible D shapes',b,'min lower',c,'stats',len(st),'remain<=50',len(r),'sec',time.monotonic()-t,flush=True)
