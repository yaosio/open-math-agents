"""Overlap pilot for first scratch marker inside H tail, independent of prefix/trailing branches.
Test conservative regular families, not assuming arbitrary majority routing is yet sound.
"""
from pathlib import Path
import runpy
from itertools import product
D0=runpy.run_path(str(Path(__file__).with_name('k6-insertion-both-prefix-nfa.py')));Lang=D0['Lang'];P=D0['P'];fixed=D0['fixed'];collide=D0['collide'];A=D0['A']
# First extra marker after H's 4, retaining at least one1 and last0; zero and one donor classes distinct marker first.
B=[]
for marker in (3,4,5):
 for order in ((1,marker),(marker,1)):
  B.append(Lang('M'+str((marker,order)),fixed(2)+[((0,),5),((0,),4)]+[((0,1),a)for a in order]+[((0,1),0),((2,),None)]))
for a,b in product(A,B):
 R=[P(a,b,q)for q in range(6)]
 for q in range(6):
  for cut in(False,True):
   if collide(a,b,q,cut,R[q],R[(q+1)%6]):print(a.kind,b.kind,q,cut)
