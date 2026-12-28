#!/usr/bin/env python3
"""Exact direct checker of projected weights for 32 flips of a 12-variable quadratic bent function.
For codim 3 assume affine span has been normalized to y1=0, three frozen coordinates.
Fourier/energy inequalities give sum weights 32, individual weights <=7, every pair <=11,
sum squares >=144. Check all patterns with first largest point normalized to 0 only.
No centroid restriction is needed; no normalization of second point, independent of C++ code.
"""
from itertools import combinations

def q(z): return ((z&7)&(z>>3)).bit_count()&1
Z=[z for z in range(64) if not q(z)]
B=[tuple(w for w in range(64) if q(w)^((w&z).bit_count()&1)) for z in Z]
assert len(Z)==36 and all(len(b)==28 for b in B)
assert all(len(set(B[i])&set(B[j]))==12 for i,j in combinations(range(36),2))
assert min(len(set(B[i])&set(B[j])&set(B[k])) for i,j,k in combinations(range(36),3))==4

def partitions(n,m,p=()):
 if not n:
  if sum(x*x for x in p)>=144 and p[0]+p[1]<=11: yield p
  return
 for w in range(min(n,m),0,-1):
  if len(p)==1 and p[0]+w>11:continue
  yield from partitions(n-w,w,p+(w,))
P=list(partitions(32,7)); assert len(P)==24
nodes=0
for p in P:
  load=[0]*64
  for w in B[0]:load[w]=p[0]
  def dfs(j, used, lower):
   global nodes
   nodes+=1
   if j==len(p): return 1
   n=0; v=p[j]
   for i in range(lower,36):
    if i in used or any(load[w]+v>18 for w in B[i]): continue
    for w in B[i]:load[w]+=v
    n+=dfs(j+1,used|{i},i+1 if j+1<len(p) and p[j+1]==v else 1)
    for w in B[i]:load[w]-=v
   return n
  count=dfs(1,{0},1)
  assert count==0,(p,count)
print('PASS',len(P),'patterns,',nodes,'nodes, zero projected configurations (without centroid cut)')
