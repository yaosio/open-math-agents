"""Exact all-length separation of the two star intermediates from K6 unique-one U to H."""
from pathlib import Path
import runpy
from itertools import product
D0=runpy.run_path(str(Path(__file__).with_name('k6-unique-one-qpair-overlap.py')));Lang=D0['Lang'];P=D0['P'];fixed=D0['fixed'];collide=D0['collide'];F=D0['A']+D0['D']+D0['S']
B=[Lang('R1',fixed(1,0,0,0)+[((0,),3),((),1),((),5),((),None)]),Lang('R2',fixed(1,0)+[((0,),3)]+fixed(0,3,1,5)+[((),None)]),Lang('R1small',fixed(1,0,0,3,1,5)+[((),None)]),Lang('R2small',fixed(1,0,2,3,1,5)+[((),None)])]
bad=[];checks=0
for a,b in product(B,F+B):
 R=[P(a,b,q)for q in range(6)]
 for q in range(6):
  for cut in(False,True):
   if a is b and not cut and q==0:continue
   checks+=1
   if collide(a,b,q,cut,R[q],R[(q+1)%6]):bad.append((a.kind,b.kind,q,cut))
print('unique-one exit route overlap',checks,'bad',len(bad),bad)
