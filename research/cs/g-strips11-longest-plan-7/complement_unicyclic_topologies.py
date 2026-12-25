"""Canonical connected unicyclic complement-incidence multigraphs
with n labeled-variable edges up to signed relabeling. Cycle of length1
(loop),2 (parallel edges), or>=3 with rooted trees attached.
Each topology gives a Cartesian product of canonical row guard choices
within bins, allowing split components (safe superset).
"""
from functional_literal_topologies import trees,size
from math import prod
from collections import Counter
import sys,json
from pathlib import Path
def canon(c):
 r=c[::-1]
 return min([c[i:]+c[:i]for i in range(len(c))]+[r[i:]+r[:i]for i in range(len(c))])
def topology(n,r):
 def rec(rem,k):
  if not k:
   if not rem:yield ()
   return
  for s in range(1,rem-k+2):
   for t in trees(s):
    for q in rec(rem-s,k-1):yield (t,)+q
 for c in rec(n,r):
  if c==canon(c):yield c
def bins(c):
 # Each edge corresponds a variable, even if it is a loop or parallel edge.
 r=len(c);E=[(i,(i+1)%r)for i in range(r)];at=r
 def add(t,v):
  nonlocal at
  for ch in t:
   w=at;at+=1;E.append((v,w));add(ch,w)
 for i,t in enumerate(c):add(t,i)
 V=[[]for _ in range(at)]
 for e,(u,v)in enumerate(E):V[u].append(2*e);V[v].append(2*e+1)
 return E,V
def rowcount(B,e):
 c=Counter(p//2 for p in B if p//2!=e//2)
 return prod(1+k for k in c.values())+1
if __name__=='__main__':
 n=7;rows=[]
 for r in range(1,n+1):
  A=[]
  for c in topology(n,r):
   E,V=bins(c);num=prod(rowcount(B,e)for B in V for e in B)
   A.append((num,r,V,E))
  print('cycle',r,'topologies',len(A),'raw sums',sum(x[0]for x in A),'min',min(x[0]for x in A),'max',max(x[0]for x in A),flush=True)
  rows+=A
 rows.sort(key=lambda x:(x[0],x[1],x[2]))
 Path('complement-unicyclic-n7.json').write_text(json.dumps(rows))
 for cap in (10**7,10**8,10**9,10**10,10**11,10**12):
  a=[x for x in rows if x[0]<=cap];print('cap',cap,'types',len(a),'raw sum',sum(x[0]for x in a),'cycles',dict(Counter(x[1]for x in a)))
