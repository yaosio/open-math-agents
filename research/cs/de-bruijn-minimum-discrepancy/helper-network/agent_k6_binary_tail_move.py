"""Move checksum-tagged donor B markers into the guarded broad chart.
Overapprox tag repeat counts by arbitrary extra 3s, actual count fixes r."""
from agent_k6_binary_tail_routes import *
def move():
 # stage (old5,old4,tempMarker,extraMarker; late5,late4a,late4b)
 P0=[(5,4,5,4,5,0,0),(0,4,5,4,5,0,0),(0,4,0,4,5,0,0),
     (0,4,0,4,5,4,0),(0,0,0,4,5,4,0),(0,0,0,4,5,4,4),(0,0,0,0,5,4,4)]
 P1=[(3,4,4,5,5,0,0),(3,4,4,0,5,0,0),(3,4,4,0,5,4,0),
     (3,0,4,0,5,4,0),(3,0,4,0,5,4,4),(3,0,0,0,5,4,4)]
 A=[]
 for b,st in [(0,P0),(1,P1)]:
  oth=1-b
  for t,(a,c,d,e,f,g,h)in enumerate(st):
   S=fix(2)+run(0)+fix(a)+run(0)+fix(c)+run(0)+fix(1)+run(oth)+fix(d)
   S+=(run(oth)+fix(3))*(2 if b==0 else 1)+star((oth,3))+run(oth)+fix(e)
   S+=fix(*([0,1]*5))+fix(f,1,g,1,h,1)+binary()
   A.append(NFA(f'b{b}_move{t}',S))
 return A
if __name__=='__main__':
 A=old()+new()+prefix()+inside0()+inside1()+tail();B=move();n=0
 # active move families are all assigned gap=sum−r with r fixed by 3 count
 for a,b in [(a,b)for a in B for b in A+B]:
  for q in range(6):
   for cut in(False,True):
    if a is b and not cut and not q:continue
    R=coll(a,b,q,cut)
    if R is not None:print(a.name,b.name,q,cut,R,flush=True);n+=1
 print('TOTAL',n)
