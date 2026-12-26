"""Exact rational generating function of monotone repair automaton.
Pure integer polynomial DP on DAG; denominators product of (1−l*t).
"""
from free_one_edit_dfa import DFA
from functools import lru_cache
from collections import Counter
from time import monotonic

def trim(a):
 while len(a)>1 and a[-1]==0:a.pop()
 return a
def add(a,b,c=1,shift=0):
 if len(a)<len(b)+shift:a.extend([0]*(len(b)+shift-len(a)))
 for i,v in enumerate(b):a[i+shift]+=c*v
 return a
def mul(a,b):
 s=[0]*(len(a)+len(b)-1)
 for i,u in enumerate(a):
  for j,v in enumerate(b):s[i+j]+=u*v
 return trim(s)
def divlin(a,l):
 if len(a)<2:return None
 q=[a[0]]
 for i in range(1,len(a)-1):q.append(a[i]+l*q[-1])
 return q if a[-1]+l*q[-1]==0 else None

def generating(E,k):
 active=set();zero=(0,)*k
 @lru_cache(None)
 def expand(V):
  z=[1]
  for i,c in enumerate(V,1):
   for _ in range(c):z=mul(z,[1,-i])
  return z
 @lru_cache(None)
 def f(i):
  if i==1:return [0],zero
  assert i not in active;active.add(i)
  C=Counter(E[i]);loop=C.pop(i,0);C.pop(1,None)
  terms=[(c,*f(j))for j,c in C.items()]
  D=tuple(max((den[l]for _,_,den in terms),default=0)for l in range(k))
  p=expand(D)[:]
  for c,num,den in terms:add(p,mul(num,expand(tuple(a-b for a,b in zip(D,den)))),c,1)
  p=trim(p);D=list(D)
  if loop:D[loop-1]+=1
  for l in range(1,k+1):
   while D[l-1]:
    q=divlin(p,l)
    if q is None:break
    p=q;D[l-1]-=1
  active.remove(i);return p,tuple(D)
 return f(0)
if __name__=='__main__':
 import sys
 for k in map(int,sys.argv[1:]or[5,6,7,8]):
  d=DFA(k);E=d.build(200000)
  if E is None:continue
  t=monotonic();p,den=generating(E,k);print('gen',k,'numerator',p,'denominator exponents',den,'seconds',round(monotonic()-t,4),flush=True)
