#!/usr/bin/env python3
"""Universal exact normal form search for nonlinear zero-XOR 8-sets and their complements."""
from itertools import combinations
from functools import reduce
from operator import xor
from collections import Counter
import time,json
def dif(P):return sum(1<<d for d in {x^y for x,y in combinations(P,2)})
def canonical(P):return min(tuple(sorted(x^p for x in P)) for p in P)
def comp(A):
 fd=dif(A);good=[]
 for x in range(64):good.append(sum(1<<y for y in range(64) if y!=x and not (fd>>(x^y)&1)))
 C={};nodes=0
 def rec(T,cand,xx):
  nonlocal nodes;nodes+=1
  if len(T)==7:
   if cand>>xx&1:
    B=T+[xx];bd=dif(B)
    if bd.bit_count()>7:C[canonical(B)]=bd
   return
  while cand:
   if cand.bit_count()<8-len(T):return
   v=(cand&-cand).bit_length()-1;cand^=1<<v
   rec(T+[v],cand&good[v],xx^v)
 rec([0],good[0]&~1,0);return C,nodes
t=time.time();results=[];tot=0
for r in range(4,7):
 basis=[1<<i for i in range(r)]
 for ext in combinations([v for v in range(1,1<<r) if v not in basis],7-r):
  A=[0]+basis+list(ext)
  if reduce(xor,A):continue
  C,nodes=comp(A);tot+=nodes;hist=Counter(d.bit_count() for d in C.values())
  maxsum=0;goodpairs=[]
  for (b,bd),(c,cd) in combinations(C.items(),2):
   s=len({x^y for x in b for y in c});maxsum=max(maxsum,s)
   if s>=48:goodpairs.append((b,c,s))
  print('r',r,'A',A,'D',dif(A).bit_count(),'Bclasses',len(C),'hist',hist,'nodes',nodes,'maxsum',maxsum,'goodpairs',len(goodpairs),'secs',time.time()-t,flush=True)
  if goodpairs:results.append((A,goodpairs));print('first',goodpairs[0],flush=True)
print('summary found',len(results),'nodes',tot,'secs',time.time()-t,flush=True)
json.dump(results,open('radius2/agent-seven-zero-xor-companions.json','w'))
