"""Exact necessary local Y shape, missing-difference and D(S) allocation tests."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
from math import comb
import json,time
@lru_cache(None)
def shapes(n):
 out=[]
 def gen(Y,k):
  if len(Y)==n:
   M=Counter(a^b for a,b in combinations(Y,2));D=sorted(M);I={x:i for i,x in enumerate(D)}
   E=sum(M[x^y]for x,y in combinations(D,2));deg=[sum(M[x^y]for y in D if x!=y)for x in D]
   masks=[sum(1<<I[x^y]for y in Y if x!=y)for x in Y]
   w=[[M[x^y]for y in D]for x in D]
   out.append((tuple(Y),D,E,deg,masks,w));return
  for x in range(1,1<<k):
   if x not in Y:gen(Y+[x],k)
  gen(Y+[1<<k],k+1)
 gen([0],0);return out

@lru_cache(None)
def possible(c,L,budget,Ds):
 m=2*c+1;tested=0
 # For each y∈Y, all m−1 differences to other Y occur in D(Y), and all except
 # eliminated exceptional positions lie in B+c. Thus at least m−1−bad_y
 # representations T+B at y∈S, forcing D(y)≥c−1−floor(bad_y/2).
 # Even with all L deletions incident to each y, the lower list must fit.
 if sum(v>=max(0,c-1-L//2)for v in Ds)<m:return False,0
 targets=sorted(Ds,reverse=True)[:m]
 for Y,D,E,deg,masks,w in shapes(m):
  l=min(L,len(D))
  if len(D)-l>18:continue
  if E-sum(sorted(deg,reverse=True)[:l])>budget:continue
  for chosen in combinations(range(len(D)),l):
   tested+=1
   removed=sum(deg[i]for i in chosen)
   if E-removed>budget:continue
   remaining=E-removed+sum(w[i][j]for i,j in combinations(chosen,2))
   if remaining>budget:continue
   mask=sum(1<<i for i in chosen)
   req=sorted([max(0,c-1-(mask&mm).bit_count()//2)for mm in masks],reverse=True)
   if any(a>b for a,b in zip(req,targets)):continue
   return True,tested
 return False,tested
if __name__=='__main__':
 R=json.load(open('a49-18-final-smallC3-survivors.json'));out=[];start=time.monotonic();ncheck=0
 for x in R:
  budget=(46+sum((i+1)**2*v for i,v in enumerate(x['h'])))//4
  Ds=tuple(sorted([(i+1)//2 for i,n in enumerate(x['h'])if(i+1)%2 for _ in range(n)]))
  good=[]
  for p in x['partitions']:
   ok=True
   for c in sorted(set(p),reverse=True):
    z,n=possible(c,len(p)-1,budget,Ds);ncheck+=n
    if not z:ok=False;break
   if ok:good.append(p)
  print(x['i'],x['eB'],'remaining',good,'sec',time.monotonic()-start,flush=True)
  if good:out.append(dict(x,partitions=good))
 print('final hist/eB variants',len(out),'tests',ncheck,'seconds',time.monotonic()-start)
 json.dump(out,open('a49-18-final-Y-survivors.json','w'))
