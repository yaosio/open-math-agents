#!/usr/bin/env python3
"""Exact nonlinear rank skeleton obstruction for seven quotient fibers."""
from itertools import combinations
from functools import lru_cache,reduce
from operator import xor
from collections import defaultdict,Counter
import time
def diffmask(P):return sum(1<<d for d in {a^b for a,b in combinations(P,2)})
def canonical(P):return min(tuple(sorted(x^p for x in P)) for p in P)
@lru_cache(maxsize=1000)
def complements(A):
 fd=diffmask(A);good=[]
 for x in range(64):good.append(sum(1<<y for y in range(64) if y!=x and not (fd>>(x^y)&1)))
 C={};nodes=0
 def rec(T,cand,xx):
  nonlocal nodes;nodes+=1
  if len(T)==7:
   if cand>>xx&1:
    B=T+[xx];bd=diffmask(B)
    if bd.bit_count()>7:C[canonical(B)]=bd
   return
  while cand:
   if cand.bit_count()<8-len(T):return
   v=(cand&-cand).bit_length()-1;cand^=1<<v
   rec(T+[v],cand&good[v],xx^v)
 rec([0],good[0]&~1,0)
 return C,nodes
@lru_cache(maxsize=500000)
def sumsize(A,B):return len({a^b for a in A for b in B})
def graph(C,threshold):
 adj=defaultdict(set)
 for a,b in combinations(C,2):
  if sumsize(a,b)>=threshold:adj[a].add(b);adj[b].add(a)
 return adj
def triangles(adj):
 for a in sorted(adj):
  for b in sorted(adj[a]):
   if b<=a:continue
   for c in sorted(adj[a]&adj[b]):
    if c>b:yield a,b,c
if __name__=='__main__':
 t=time.time();seeds={4:(0,1,2,4,8,3,5,9),5:(0,1,2,4,8,16,3,28),6:(0,1,2,4,8,16,32,63)}
 for r,A in seeds.items():
  assert reduce(xor,A)==0
  C,nodes=complements(A)
  print('rank',r,'nonlinear complements',Counter(d.bit_count() for d in C.values()),'nodes',nodes,flush=True)
  if r==6:assert not C;continue
  if r==5:
   # Low1 needs an opposite pair with sum>=55; low2 needs triangle all ≥48.
   adj=graph(C,48);maxsum=max(sumsize(a,b) for a,b in combinations(C,2))
   tri=sum(1 for _ in triangles(adj))
   print('rank5 edges',sum(map(len,adj.values()))//2,'triangles',tri,'max mutual sum',maxsum,flush=True)
   assert not tri and maxsum<55
   continue
  C={b:bd for b,bd in C.items() if bd.bit_count()==13}
  # Low1: choose rank4 seed A in triple containing 9. Opposite all-eight triple
  # has mutual sums ≥56. No triangle.
  adj=graph(C,56);tri=sum(1 for _ in triangles(adj))
  print('rank4 low1 edges',sum(map(len,adj.values()))//2,'triangles',tri,flush=True);assert not tri
  # Low2: any opposite triple (all cross-complement seed, pair sums≥48),
  # must have two additional rank4 complements that sum≥48 with A.
  adj=graph(C,48);ntri=0;h=Counter()
  for B,D,E in triangles(adj):
   ntri+=1; BD=C[B]|C[D]|C[E]
   nA=sum(cd.bit_count()==13 and not cd&BD and sumsize(A,c)>=48 for c,cd in complements(B)[0].items())
   h[nA]+=1
   assert nA<2
  print('rank4 low2 edges',sum(map(len,adj.values()))//2,'triangles',ntri,'additional companions hist',h,flush=True)
 print('PASS secs',time.time()-t,flush=True)
