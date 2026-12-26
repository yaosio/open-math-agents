"""All-length separation of hypercube direct-star policy (N>=6) from widened square stages.
Languages conservatively omit some residual conditions but retain W10-critical and special redirects.
"""
from pathlib import Path
import runpy
from itertools import product
D0=runpy.run_path(str(Path(__file__).with_name('k6-insertion-both-prefix-nfa.py')));Lang=D0['Lang'];P=D0['P'];fixed=D0['fixed'];collide=D0['collide'];A=D0['A'];D=[]
for j in (0,1,2):
 for a,b in product((0,1),repeat=2):
  if j==2 and (a,b)==(0,1):continue
  m=2-j
  if j==0 and (a,b)==(0,1):required=0
  elif j==0 and (a,b) in ((0,0),(1,0)):required=1
  else:required=None
  v=(a,4) if a==b else (4,b)
  for pre in product((0,1),repeat=m):
   mid=[] if required is None or required in pre else [((0,1),required)]
   st=fixed(2,*pre)+mid+[((0,1),v[0])]+fixed(v[1],0,*([1]*j))+[((),None)]
   D.append(Lang('D'+str((j,a,b,pre)),st))
# j0 special redirects with prefix length >=2.
D.append(Lang('special10',fixed(2,4,0)+[((0,),1)]+fixed(0,0)+[((),None)]))
D.append(Lang('special01',fixed(2,1)+[((1,),4)]+fixed(0,1,0)+[((),None)]))
bad=[];checks=0
for a,b in product([a for a in A if not a.kind.startswith('O') and a.kind not in ('X','Y','W00')],D):
 R=[P(a,b,q)for q in range(6)]
 for q in range(6):
  for cut in(False,True):
   checks+=1
   if collide(a,b,q,cut,R[q],R[(q+1)%6]):bad.append((a.kind,b.kind,q,cut))
print('2cube policy-stage overlap',checks,'bad',len(bad),bad)
