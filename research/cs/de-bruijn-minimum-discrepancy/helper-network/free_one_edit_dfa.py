"""Exact regular-language DFA for words with no free one-substitution neighbor.
Dominance pruning of the nondeterministic post-edit free predicate states.
"""
from functools import lru_cache
from collections import deque,Counter
from itertools import product
from time import monotonic
class DFA:
 def __init__(self,k):self.k=k;self.full=(1<<k)-1
 @lru_cache(None)
 def step(self,s,x):
  seen,ok=s;ok|=1<<x
  if seen>>(x-2)%self.k&1:ok|=1<<((x-1)%self.k)
  return (seen|1<<x,ok)
 def accept(self,s):return s[1]==self.full
 @lru_cache(None)
 def dominates(self,s,t):return s[0]|t[0]==s[0]and s[1]|t[1]==s[1]
 def reduce(self,S):
  # Sort descending number of seen/satisfied letters; dominators first.
  out=[]
  for s in sorted(S,key=lambda s:(s[0].bit_count()+s[1].bit_count(),s),reverse=True):
   if not any(self.dominates(t,s)for t in out):out.append(s)
  return tuple(sorted(out))
 def next(self,Q,x):
  if Q is None:return None
  s,E=Q;v=self.step(s,x);S={self.step(t,x)for t in E};S.update(self.step(s,a)for a in range(self.k))
  if any(self.accept(t)for t in S):return None
  return v,self.reduce(S)
 def build(self,cap=100000):
  start=((0,0),());I={start:0,None:1};Q=[start,None];edges=[];t=monotonic()
  for s in Q:
   row=[]
   for x in range(self.k):
    z=self.next(s,x)
    if z not in I:I[z]=len(Q);Q.append(z)
    row.append(I[z])
   edges.append(row)
   if len(Q)>=cap:print('cap',self.k,len(Q),'processed',len(edges),'sec',monotonic()-t,flush=True);return None
  print('build',self.k,'states',len(Q),'edges',len(Q)*self.k,'sec',round(monotonic()-t,4),'max_antichain',max(len(s[1])for s in Q if s),flush=True)
  return edges
 def count(self,E,n):
  v=[0]*len(E);v[0]=1;out=[]
  for i in range(1,n+1):
   w=[0]*len(E)
   for x,c in enumerate(v):
    if not c:continue
    for y in E[x]:w[y]+=c
   v=w;out.append(sum(v)-v[1])
  return out
if __name__=='__main__':
 from sys import argv
 for k in map(int,argv[1:]or[3,4,5,6]):
  D=DFA(k);E=D.build(100000)
  if E:
   C=D.count(E,50);print('counts n1..10',C[:10],'n50',C[-1],flush=True)

def generating(E):
 from sympy import Symbol,cancel,factor,apart
 t=Symbol('t');active=set()
 @lru_cache(None)
 def f(i):
  if i==1:return 0
  assert i not in active,('cycle',i);active.add(i)
  C=Counter(E[i]);loops=C.pop(i,0)
  z=cancel((1+t*sum(c*f(j)for j,c in C.items()))/(1-loops*t));active.remove(i);return z
 g=f(0);return factor(g),apart(g,t)
