"""Test arbitrary binary insertions into overlap-free sole0 square skeleton.
A candidate family has U=0* 1 0* 1 [01]* after common first 3 slots.
Replace first U-one by4 in exit as prescribed. Each stage has fixed marker
and unrestricted self loops; no length cutoff and no support obligations.
The insertion safety/subdivision is independent; noncollision is tested here.
"""
from marker_language_overlap import Product,collide
from itertools import product
class Lang:
 def __init__(self,name,stages):
  self.kind=name;self.k=6;self.full=0;self.beta_bit=1;self.start=0;self.move=[]
  for loops,mark in stages:
   i=len(self.move);self.move.append({a:(i,0)for a in loops})
   if mark is not None:
    assert mark not in loops
    self.move[-1][mark]=(i+1,0)
  self.accept=len(self.move)-1
def fixed(*x):return [((),a) for a in x]
# Append U with first two ones and arbitrary binary suffix, optionally trailing mark.
# Last suffix mark 3 or0 (0 conflicts with unrestricted binary suffix for U exit).
# Split alternative final0 by allowing nondeterminism: for U exit, use reverse
# label language with final0 as marker via suffix pattern [01]*0.
# We implement target with last0 by replacing final suffix loop transition
# nondeterministically would require separate NFA; skip this family here.
def T(prefix,edited=False,end=None):
 st=fixed(*prefix)+[((0,),4 if edited else 1),((0,),1)]
 if end is None:return st+[((0,1),None)]
 return st+[((0,1),end),((),None)]
A=[]
for s in (1,2,3):A.append(Lang('O'+str(s),fixed(s)+[((1,),0),((0,1),None)]))
# X,Y,W00 have intended overlap with ordinary marker.
for name,p in [('X',(1,0,1)),('Y',(3,0,1)),('W00',(2,0,1)),('W01',(2,0,5)),('W10',(2,4,1)),('W11',(2,4,5)),('V',(3,5)),('V1',(3,5)),('V2',(2,5))]:
 A.append(Lang(name,T(p,name in ('V1','V2'),3 if name.startswith('V')else None)))
bad=[]
for a,b in product(A,repeat=2):
 if a.kind.startswith('O')and b.kind.startswith('O'):continue
 if a.kind in ['X','Y','W00']and b.kind.startswith('O') or b.kind in ['X','Y','W00']and a.kind.startswith('O'):continue
 P=[Product(a,b,q)for q in range(6)]
 for q in range(6):
  for cut in(False,True):
   if not cut and q==0 and a is b:continue
   if collide(a,b,q,cut,P[q],P[(q+1)%6]):bad.append((a.kind,b.kind,q,cut))
print('All-length overlap checks, excluding intended ordinary-source overlaps: bad',len(bad),bad[:40])
