#!/usr/bin/env python3
"""Canonical first/last flip pair reps, modulo coordinate permutations fixing goal
and reversal followed by XOR goal. In reverse, flip guards on their own effect
coordinate change to the opposite old value; other guards stay before XOR.
"""
import sys
n,g=map(int,sys.argv[1:])
seen={}
for i in range(n):
 for j in range(n):
  sig=(min(g>>i&1,g>>j&1),max(g>>i&1,g>>j&1),i==j)
  seen.setdefault(sig,(i,j))
for sig,(i,j) in sorted(seen.items()):
 print(i,j)
