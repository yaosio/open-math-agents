"""Exact targeted cost recursion; no tables up to the input integer.
Uses exact maximal E(k), pruned additive smaller budget, factored multiplicative branches.
"""
from frontier import upper
from functools import lru_cache
from bisect import bisect_left
from math import prod,isqrt
from sympy import factorint
import sys,time,json

class Search:
 def __init__(self,K):
  self.E=upper(K);self.calls=0;self.pairs=0;self.add_branches=0;self.mul_branches=0;self.dag={};self.factorizations={};self.min_true={};self.max_false={}
 @lru_cache(None)
 def factors(self,n):
  f={int(p):int(e) for p,e in factorint(n).items()};assert prod(p**e for p,e in f.items())==n;self.factorizations[n]=f
  ds=[1]
  for p,e in f.items():ds=[d*p**i for d in ds for i in range(e+1)]
  return sorted(d for d in ds if 2<=d<=isqrt(n))
 def mincost(self,n):return bisect_left(self.E,n)
 def reach(self,n,k):
  self.calls+=1
  if n<=0 or k<=0 or self.E[k]<n:return False
  if n<=k:return True
  if self.max_false.get(n,-1)>=k:return False
  if self.min_true.get(n,10**9)<=k:return True
  a=self.recur(n,k)
  if a:self.min_true[n]=min(self.min_true.get(n,10**9),k)
  else:self.max_false[n]=max(self.max_false.get(n,-1),k)
  return a
 def recur(self,n,k):
  # At minimal cost for a factorization, padded reachable is exact; try every split.
  reason=[]
  for x in self.factors(n):
   y=n//x;lo=self.mincost(x);hi=k-self.mincost(y)
   for a in range(lo,hi+1):
    self.mul_branches+=1
    if not self.reach(x,a):reason.append(('m',x,a,x,a));continue
    if not self.reach(y,k-a):reason.append(('m',x,a,y,k-a));continue
    return True
  # Split by small *cost*, not necessarily the smaller summand. For any addition some side has a<=k/2.
  for a in range(1,k//2+1):
   b=k-a;lo=max(1,n-self.E[b]);hi=min(n-1,self.E[a])
   if hi<lo:continue
   for x in range(lo,hi+1):
    self.add_branches+=1;y=n-x
    if not self.reach(x,a):reason.append(('a',x,a,x,a));continue
    if not self.reach(y,b):reason.append(('a',x,a,y,b));continue
    return True
  self.dag[n,k]=reason
  return False
if __name__=='__main__':
 n=int(sys.argv[1]);K=2*n-1;s=Search(K);T=2**n;start=time.perf_counter();print('target',T,'cost',K,'result',s.reach(T,K),'seconds',time.perf_counter()-start,'calls',s.calls,'dag',len(s.dag),'add',s.add_branches,'mul',s.mul_branches,'factorizations',len(s.factorizations),flush=True)
 json.dump({'n':n,'E':s.E,'dag':[[a,b,v] for (a,b),v in s.dag.items()],'factorizations':list(s.factorizations.items()),'max_false':s.max_false},open(f'intcomplexity/target{n}.json','w'))
