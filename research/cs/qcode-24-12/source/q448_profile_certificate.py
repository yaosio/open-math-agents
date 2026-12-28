#!/usr/bin/env python3
"""Replay exact Q448 rare-label quotient narrowing and normalized families."""
from q448_pattern_two import *
counts=[0,0,0,0]
for k in range(4):
 for T in combinations_with_replacement(points,k):
  if not (feasible(T,True) and feasible(T)):continue
  counts[k]+=1
  if k<2:raise AssertionError(T)
  if k==2:
   assert T[0]==T[1] and T[0][0]!=1 and T[0][1]!=1
  else:
   assert len(set(T))==3
   if len({x for x,y in T})!=1:T=tuple((y,x)for x,y in T)
   assert len({x for x,y in T})==1
   assert T[0][0]!=1
   ys=[y for x,y in T];assert all(y not in(0,1) for y in ys) and ys[0]^ys[1]^ys[2]==1
assert counts==[0,0,49,56]
print('Q448 exact profile counts',counts,'five normalized families')
