"""All-length q-dependent unique-one pair separation against ordinary,
widest insertion-square, and residual hypercube direct-star languages.
"""
import runpy
from pathlib import Path
from itertools import product
D0=runpy.run_path(str(Path(__file__).with_name('k6_residual_hypercube_overlap.py')));Lang=D0['Lang'];P=D0['P'];fixed=D0['fixed'];collide=D0['collide'];A=D0['A'];D=D0['D'];S=[]
for h in (1,3,2):S.append(Lang('O'+str(h),fixed(h,0,0,0,0)+[((0,),None)]))
for h in (2,4):S.append(Lang('pair'+str(h),fixed(h,0,0)+[((0,),3),((),1),((),None)]))
S.append(Lang('Exit',fixed(2,0)+[((0,),3),((),1),((),5),((),None)]))
for name,items in [('internal',S),('others',A+D)]:
 out=[];checks=0
 for a,b in product(S,items):
  if name=='others' and a.kind.startswith('O')and b.kind.startswith('O'):continue
  R=[P(a,b,q)for q in range(6)]
  for q in range(6):
   for cut in(False,True):
    if a is b and not cut and q==0:continue
    checks+=1
    if collide(a,b,q,cut,R[q],R[(q+1)%6]):out.append((a.kind,b.kind,q,cut))
 print(name,checks,'bad',len(out),out)
