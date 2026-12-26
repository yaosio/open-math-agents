"""Candidate arbitrary binary B scratch tags, exact all-length collision."""
from agent_k6_internal_second_zero_routes import *
def tail():
 A=fix(2)+run(0)+fix(5)+run(0)+fix(4)+run(0)+fix(1)
 A1=fix(2)+run(0)+fix(3)+run(0)+fix(4)+run(0)+fix(1)
 # repeated (other^*3) needs a finite union; build one NFA for each h.
 R=binary()+fix(0)+run(2)
 B=[NFA('b1_first',A+run(0)+fix(4)+R)]
 for h in range(18):
  B.append(NFA('b0_tag'+str(h),A+run(1)+fix(5)+(run(1)+fix(3))*h+R))
 for h in range(17):
  B.append(NFA('b1_tag'+str(h),A1+run(0)+fix(4)+(run(0)+fix(3))*h+R))
 for j in range(2,18,3):
  B.extend([NFA('b0_active'+str(j),A+run(1)+fix(5)+(run(1)+fix(3))*j+run(1)+fix(4)+binary()+run(2)),
            NFA('b1_active'+str(j),A1+run(0)+fix(4)+(run(0)+fix(3))*(j-1)+run(0)+fix(5)+binary()+run(2))])
 return B
if __name__=='__main__':
 A=old()+new()+prefix()+inside0()+inside1();B=tail();n=0
 for a,b in [(a,b)for a in B for b in A+B]:
  for q in range(6):
   for cut in(False,True):
    if a is b and not cut and not q:continue
    R=coll(a,b,q,cut)
    if R is not None:print(a.name,b.name,q,cut,R,flush=True);n+=1
 print('TOTAL',n)
