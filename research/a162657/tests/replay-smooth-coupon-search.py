"""Independent exact replay using first index below threshold, instead
of the main solver's first minimal exponent. Both use rational
arithmetic; no witness-size/exponent cutoff. Timeout is inconclusive."""
from fractions import Fraction as Q
from math import prod
from itertools import combinations
from functools import lru_cache
from pathlib import Path
import json,signal
def primes_lt(n):
 return [p for p in range(2,n) if all(p%d for d in range(2,int(p**.5)+1))]
@lru_cache(maxsize=100000)
def row(p,e):return Q(sum(p**j for j in range(e+1)),p**e)
def strip(n,P):
 for p in P:
  while n%p==0:n//=p
 return n
def solve(p,A,D,timeout=15):
 P=tuple(primes_lt(p));target=Q(A,D);nodes=0
 @lru_cache(maxsize=200000)
 def rec(S,t,L):
  nonlocal nodes
  nodes+=1
  if not S:return t==1
  den=t.denominator;ls=[]
  for r,l in zip(S,L):
   k=0
   while den%r==0:den//=r;k+=1
   ls.append(max(k,l))
  if den!=1:return False
  L=tuple(ls)
  lo=prod((row(r,l) for r,l in zip(S,L)),start=Q(1))
  hi=prod((Q(r,r-1) for r in S),start=Q(1))
  if t<lo or t>=hi:return False
  if t==lo:return True
  B=1
  while prod((row(r,max(B,l)) for r,l in zip(S,L)),start=Q(1))<=t:B*=2
  low=1
  while low<B:
   m=(low+B)//2
   if prod((row(r,max(m,l)) for r,l in zip(S,L)),start=Q(1))>t:B=m
   else:low=m+1
  for i,r in enumerate(S):
   bounds=tuple((max(B,l) if j<i else l) for j,l in enumerate(L) if j!=i)
   for e in range(L[i],B):
    u=row(r,e)
    if t.numerator%strip(u.numerator,S):continue
    if rec(S[:i]+S[i+1:],t/u,bounds):return True
  return False
 def run():
  for k in range(len(P)+1):
   for S in combinations(P,k):
    if strip(D,S)!=1:continue
    if rec(S,target,tuple(1 for _ in S)):return True
  return False
 def alarm(*_):raise TimeoutError
 signal.signal(signal.SIGALRM,alarm);signal.alarm(timeout)
 try:return run(),nodes
 except TimeoutError:return None,nodes
 finally:signal.alarm(0)
w=Path(__file__).parent
for line in (w/'exact-smooth-coupon-search2.jsonl').read_text().splitlines():
 r=json.loads(line);expected=r['status']=='found'
 found,n=solve(r['p'],r['A'],r['F'])
 if found is not None:assert expected==found,(r,found)
 print(json.dumps(dict(p=r['p'],A=r['A'],F=r['F'],expected=expected,replay=found,nodes=n)),flush=True)
