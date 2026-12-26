"""Check wide square vs any direct star, with exact sufficient restrictions for 2-cube policy.
All direct words have unique4, a 1 somewhere and a 0 later than 4.
They have at most 2 ones after marker unless a 0 is before marker.
"""
from pathlib import Path
import runpy
from itertools import product,permutations
D0=runpy.run_path(str(Path(__file__).with_name('k6-insertion-both-prefix-nfa.py')));Lang=D0['Lang'];P=D0['P'];fixed=D0['fixed'];collide=D0['collide'];A=D0['A'];S=[]
# Case prefix contains0; either prefix contains1 or suffix does.
for t in ((0,1),(1,0)):S.append(Lang('Dpre'+str(t),fixed(2)+[((0,1),x)for x in t]+[((0,1),4),((0,1),0),((0,1),None)]))
for t in ((0,1),(1,0)):S.append(Lang('Dpost'+str(t),fixed(2)+[((0,1),0),((0,1),4)]+[((0,1),x)for x in t]+[((0,1),None)]))
# Case no zero before marker; prefix ones. Suffix 0,1 count one ≤2, at least1 zero.
for m in (0,1):
 for j in range(1-m,3):
  for r in range(j+1):
   pre=fixed(2,1)+[((1,),4)] if m else fixed(2,4)
   suf=[]
   for i in range(j+1):
    if i==r:suf+=fixed(0)
    suf+=[((0,),1 if i<j else None)]
   S.append(Lang('Dlim'+str((m,j,r)),pre+suf))
bad=[];checks=0
for a,b in product([a for a in A if not a.kind.startswith('O') and a.kind not in ('X','Y','W00')],S):
 R=[P(a,b,q)for q in range(6)]
 for q in range(6):
  for cut in(False,True):
   checks+=1
   if collide(a,b,q,cut,R[q],R[(q+1)%6]):bad.append((a.kind,b.kind,q,cut))
print('2cube broad-stage overlap',checks,'bad',len(bad),bad)
from k6_insertion_direct_overlap import witness
for a,b,q,c in bad:
 x=witness(next(x for x in A if x.kind==a),next(x for x in S if x.kind==b),q,c)
 print(a,b,q,c,x)
