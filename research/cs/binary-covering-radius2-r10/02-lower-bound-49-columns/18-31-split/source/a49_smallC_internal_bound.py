"""Minimum number of incident rectangles to other exceptional C sites, inferred from local Y."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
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
   out.append((tuple(Y),D,E,deg,masks,w,[M[d]for d in D]));return
  for x in range(1,1<<k):
   if x not in Y:gen(Y+[x],k)
  gen(Y+[1<<k],k+1)
 gen([0],0);return out
@lru_cache(None)
def mininc(c,L,budget,Ds):
 m=2*c+1;targets=sorted(Ds,reverse=True)[:m];best=10000;tests=0
 for Y,D,E,deg,masks,w,M in shapes(m):
  for l in range(max(0,len(D)-18),min(L,len(D))+1):
   # Each deleted direction costs at least one rectangle at this center.
   if l>=best:break
   if sum(v>=max(0,c-1-l//2)for v in Ds)<m:continue
   if E-sum(sorted(deg,reverse=True)[:l])>budget:continue
   for chosen in combinations(range(len(D)),l):
    tests+=1
    inc=sum(M[i]for i in chosen)
    if inc>=best:continue
    removed=sum(deg[i]for i in chosen)
    if E-removed>budget:continue
    if E-removed+sum(w[i][j]for i,j in combinations(chosen,2))>budget:continue
    mask=sum(1<<i for i in chosen)
    req=sorted([max(0,c-1-(mask&mm).bit_count()//2)for mm in masks],reverse=True)
    if any(a>b for a,b in zip(req,targets)):continue
    best=inc
    if best==0:return best,tests
 return best,tests
if __name__=='__main__':
 R=json.load(open('a49-18-final-Y-survivors.json'));out=[];start=time.monotonic()
 for x in R:
  budget=(46+sum((i+1)**2*v for i,v in enumerate(x['h'])))//4
  Ds=tuple(sorted([(i+1)//2 for i,n in enumerate(x['h'])if(i+1)%2 for _ in range(n)]))
  opts=[]
  for p in x['partitions']:
   inc=[mininc(c,len(p)-1,budget,Ds)[0]for c in p];z=(sum(inc)+1)//2
   print(x['i'],x['eB'],p,'incident lower',inc,'internal lower',z,flush=True)
   opts.append({'C':p,'inc':inc,'edgeLower':z})
  out.append(dict(x,opts=opts))
 print('seconds',time.monotonic()-start)
 json.dump(out,open('a49-18-final-smallC-inc.json','w'))
