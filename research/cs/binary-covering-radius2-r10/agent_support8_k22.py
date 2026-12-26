#!/usr/bin/env python3
"""Exact K2,2 zero-XOR nonlinear skeletons, same-side sums≥48."""
from agent_seven_rank_checker import complements,diffmask,sumsize
from itertools import combinations
from collections import Counter
import json,time
seeds={4:(0,1,2,4,8,3,5,9),5:(0,1,2,4,8,16,3,28)}
t=time.time()
for r,A in seeds.items():
 C,nodes=complements(A);C={b:d for b,d in C.items() if d.bit_count() in [13,22]}
 h=Counter(); profiles=Counter();candidate=[]
 for (b,bd),(c,cd) in combinations(C.items(),2):
  if sumsize(b,c)<48:continue
  Z=bd|cd
  D=[(d,dd) for d,dd in complements(b)[0].items() if dd.bit_count() in [13,22] and not dd&Z and sumsize(A,d)>=48]
  h[len(D)]+=1
  for d,dd in D:
   profiles[(r,dd.bit_count(),bd.bit_count(),cd.bit_count(),sumsize(A,d),sumsize(b,c))]+=1
   if len(candidate)<1000:candidate.append((A,d,b,c))
 print('seed rank',r,'counter',h,'profiles',profiles,'secs',time.time()-t,flush=True)
 json.dump(candidate,open(f'radius2/agent-support8-k22-seed{r}.json','w'))
