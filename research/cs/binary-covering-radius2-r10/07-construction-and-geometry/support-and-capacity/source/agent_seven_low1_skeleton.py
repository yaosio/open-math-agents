#!/usr/bin/env python3
"""Search seven-support all-eight profile, exploiting zero-XOR nonlinear complement classes."""
from itertools import combinations,product
from functools import lru_cache
from collections import defaultdict,Counter
import time,json,sys
# import definitions only to avoid running classification loop
import types
src=open('radius2/agent_seven_zero_xor_companions.py').read().split('t=time.time();results=')[0]
exec(src)
FULL=(1<<64)-1;NONZERO=FULL^1
def mask(P):return sum(1<<x for x in P)
@lru_cache(maxsize=None)
def pair_sum(A,B):return mask({a^b for a in A for b in B})
def missing(A,B):return FULL^pair_sum(A,B)
@lru_cache(maxsize=50000)
def translates(A):return tuple(mask(x^a for a in A) for x in range(64))
def offset(A,B,C,d):
 M1,M2,M3=missing(A,B),missing(A,C),missing(B,C)
 P,Q,R=translates(A),translates(B),translates(C)
 for T in range(64):
  if M1&~(R[T]|R[T^d]):continue
  if M2&~(Q[T]|Q[T^d]):continue
  if M3&~(P[T]|P[T^d]):continue
  return T
 return -1
@lru_cache(maxsize=1000)
def complements(A):return comp(A)[0]
def verify(A,B,C,D,E,F,d,T,U):
 # quotient support 0(extra), {1,2,3} and {4,8,12}, within-triple doubles.
 S=[0,d]
 for q,P,t in [(1,A,T),(2,B,0),(3,C,0),(4,D,U),(8,E,0),(12,F,0)]:S.extend((q<<6)|(x^t) for x in P)
 assert len(S)==len(set(S))==50
 assert len({a^b for a,b in combinations(S,2)})==1023
 print('SOLUTION',S,flush=True);json.dump({'columns':[s for s in S if s]},open('radius2/agent-seven-triple-solution.json','w'))
if __name__=='__main__':
 rank=int(sys.argv[1]) if len(sys.argv)>1 else 5
 A=tuple([0,1,2,4,8,16,3,28] if rank==5 else [0,1,2,4,8,3,5,9])
 assert reduce(xor,A)==0
 t=time.time();C=complements(A); print('seed',A,'complements',len(C),flush=True)
 C={a:d for a,d in C.items() if d.bit_count()==13}
 adj=defaultdict(set)
 for b,c in combinations(C,2):
  if pair_sum(b,c).bit_count()>=56:adj[b].add(c);adj[c].add(b)
 print('edges',sum(map(len,adj.values()))//2,'secs',time.time()-t,flush=True)
 counter=Counter();best=0
 for B in C:
  for D in sorted(adj[B]):
   if D<=B:continue
   for E in sorted(adj[B]&adj[D]):
    if E<=D:continue
    counter['tri']+=1
    # Complement A-side further high fibers, avoid B/D/E differences and have within sum≥48.
    BD=C[B]|C[D]|C[E]
    if BD.bit_count()+dif(A).bit_count()>63:continue
    counter['tri-dif']+=1
    As=complements(B)
    F=[(c,cd) for c,cd in As.items() if cd.bit_count()==13 and not cd&BD and pair_sum(A,c).bit_count()>=55]
    if not F:continue
    print('LOW1 potential',A,B,D,E,F[:2],flush=True)
    counter['tri-1A']+=1
    for (a,ad),(b,bd) in combinations(F,2):
     counter['pair']+=1
     if pair_sum(a,b).bit_count()<48:continue
     adf=ad|bd|dif(A)|BD;covered=adf.bit_count()
     if covered>best: best=covered;print('best dif',best,'counter',counter,'secs',time.time()-t,flush=True)
     if covered<62:continue
     counter['coverage']+=1
     ds=[d for d in range(1,64) if NONZERO&~(adf|(1<<d))==0]
     for d in ds:
      U=offset(B,D,E,d)
      if U<0:continue
      counter['offsetB']+=1
      T=offset(A,a,b,d)
      if T>=0:verify(A,a,b,B,D,E,d,T,U);sys.exit()
  if counter['tri'] and counter['tri']%1000<10:print('progress',counter,'best',best,'secs',time.time()-t,flush=True)
 print('done',counter,'best',best,'secs',time.time()-t,flush=True)
