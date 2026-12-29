"""Rigorous upper counts for no-three-word case via disjoint 3D line-free blocks."""
from itertools import product
from math import comb,log10
import json,time
def conv(a,b,cap=100):
 r=[0]*min(len(a)+len(b)-1,cap+1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):
   if i+j<len(r):r[i+j]+=x*y
 return r
def power(a,n,cap=100):
 r=[1]
 for _ in range(n):r=conv(r,a,cap)
 return r
# A line-free 2D 3x3 slice has no full row or column.
L=[sum(1<<i for i in range(9) if i//3==c) for c in range(3)]+[sum(1<<i for i in range(9) if i%3==c) for c in range(3)]
V=[m for m in range(512) if all(m&l!=l for l in L)];Z=[[0]*10 for _ in range(512)]
for U in range(512):
 for a in V:
  if a&~U==0:Z[U][a.bit_count()]+=1
p=[0]*28;forced=[0]*28;t=time.monotonic()
for a in V:
 for b in V:
  h=a&b;s=a.bit_count()+b.bit_count()
  for c,n in enumerate(Z[511^h]):
   if n:p[s+c]+=n
   if n and h&1:forced[s+c]+=n
# independent inclusion of one line-free column block and fixed chosen origin/e0.
raw=comb(241,98)
one=power([1,3,3],80)[98] # anchor line fixed 2 of3; no choices there
# 5D ->27 independent 2D planes. Anchor pair lies in one plane, first-axis row.
p2=[sum(m.bit_count()==k for m in V) for k in range(10)]
f2=[sum(m.bit_count()==k and (m&((1<<0)|(1<<3)))==((1<<0)|(1<<3)) for m in V) for k in range(10)]
two=conv(f2,power(p2,26))[100]
three=conv(forced,power(p,8))[100]
print('2D patterns',len(V),'3D patterns',sum(p),'forced 3D',sum(forced),'poly',p,'forced',forced,flush=True)
for name,v in [('raw anchored',raw),('one direction',one),('two directions',two),('three directions',three)]:
 print(name,'exact count',v,'log10',log10(v),'factor vs raw',float(raw/v),flush=True)
print('three implies no full line in three of five retained directions only; rigorous upper bound for all five',flush=True)
json.dump(dict(raw=raw,one=one,two=two,three=three,p3=p,forced=forced),open('/tmp/a373-linefree-count.json','w'),indent=2)
