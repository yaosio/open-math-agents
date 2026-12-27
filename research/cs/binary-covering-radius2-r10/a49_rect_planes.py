"""Exact necessary plane-incidence constraints for heavy cross-sum collisions."""
from collections import Counter
from itertools import combinations
from math import comb
from functools import lru_cache
import json,time
@lru_cache(None)
def planes(n,nh):
 # First n sites labeled; first nh sites have r>=4; others cannot lie in a parallel rectangle plane.
 # Normalize affine basis greedily: new independent vector is next coordinate.
 out=set();total=0
 def gen(A,r):
  nonlocal total
  if len(A)==nh:
   total+=1
   p=tuple(I for I in combinations(range(nh),4)if A[I[0]]^A[I[1]]^A[I[2]]^A[I[3]]==0)
   out.add(p);return
  old=set(A)
  for x in range(1,1<<r):
   if x not in old:gen(A+[x],r)
  gen(A+[1<<r],r+1)
 gen([0],0)
 return sorted(out),total
def check(h):
 r=sorted([i+1 for i in range(2,len(h)+1)for _ in range(h[i-1])],reverse=True);L=h[0];n=len(r);nh=sum(x>=4 for x in r)
 pair=list(combinations(range(n),2));ind={x:i for i,x in enumerate(pair)}
 cap=[min(r[i],r[j])//2 for i,j in pair];deg=[comb(x,2)for x in r];need=(sum(deg)-L+1)//2
 # If high-heavy edges use fewer than need, insufficient low-degree leaves.
 # For any chosen common intersection plane, it persists at all four shift vertices.
 # Each pair of parallel edges at a heavy vertex corresponds to one such plane.
 stats=Counter();P,tot=planes(n,nh)
 for p in P:
  stats['shapes']+=1
  pe=[tuple(ind[e]for e in combinations(F,2))for F in p]
  covered=set(x for pp in pe for x in pp)
  maxC=sum(cap[i]if i in covered else 1 for i in range(len(pair)))
  if maxC<need:stats['capacity reject']+=1;continue
  if any(sum(cap[idx]if idx in covered else 1 for idx,e in enumerate(pair)if i in e)+L<deg[i]for i in range(n)):continue
  # Plane variables: total on each edge = choose(c,2) in {0,1,3,6,...}.
  cvals=[{comb(x,2):x for x in range(2,cap[i]+1)}for i in range(len(pair))]
  E=[0]*len(pair);limit=[comb(c,2)for c in cap]
  # Max possible optional simple edges subject to degree caps (necessary upper bound only).
  # No need to find them exactly for rejecting a profile.
  def rec(j):
   stats['plane nodes']+=1
   if j==len(pe):
    mandatory=[0]*n;optional=[0]*n;cnt=0;opt=0
    for k,(a,b) in enumerate(pair):
     v=E[k]
     if v:
      if v not in cvals[k]:return False
      c=cvals[k][v];mandatory[a]+=c;mandatory[b]+=c;cnt+=c
     else:optional[a]+=1;optional[b]+=1;opt+=1
    if cnt+opt<need or any(mandatory[i]>deg[i]for i in range(n)):return False
    bound=sum(min(optional[i],deg[i]-mandatory[i]) for i in range(n))//2
    return cnt+min(bound,opt)>=need
   e=pe[j]
   mx=min(limit[k]-E[k]for k in e)
   for v in range(mx+1):
    if v:
     for k in e:E[k]+=1
    if rec(j+1):
     for k in e:E[k]-=v
     return True
   for k in e:E[k]-=mx
   return False
  if rec(0):stats['feasible']+=1;return True,stats,tot,r
 return False,stats,tot,r
if __name__=='__main__':
 R=json.load(open('a49-18-rect-hist-survivors.json'));new=[]
 for h in R['26']:
  t=time.monotonic();ok,st,tot,r=check(h);print('hist',h,'r',r,'affine configurations',tot,st,'feasible',ok,'seconds',time.monotonic()-t,flush=True)
  if ok:new.append(h)
 print('remain',len(new))
