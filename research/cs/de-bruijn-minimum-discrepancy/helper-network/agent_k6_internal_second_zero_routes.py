"""Rich zero-run after original4 before first retained1."""
from agent_k6_internal_zero_routes import *
def inside1():
 T0=fix(1)+binary()+fix(0);T=fix(4)+T0
 # m,n,p<120.
 P0=fix(2)+run(0)+fix(5)+run(0)+fix(4,5)
 P=P0+run(3,2,17)
 G=fix(*([0,1]*40))+star(0,1)+run(0,0,1)
 R1=fix(*([0,1]*5))+fix(5,1)+fix(*([0,1]*34))+star(0,1)+run(0,0,1)
 R2=fix(*([0,1]*5))+fix(5,1,4,1)+fix(*([0,1]*33))+star(0,1)+run(0,0,1)
 C=star(0,1)+run(0,0,1)
 Q=fix(2)+run(0)+fix(0)+run(0)+fix(4,5)+run(3,2,17)
 Q0=fix(2)+run(0)+fix(0)+run(0)+fix(4,0)+run(3,2,17)
 Q00=fix(2)+run(0)+fix(0)+run(0)+fix(0,0)+run(3,2,17)
 return [NFA('internal1_tag',P0+run(3,0,17)+run(0,24)+T0+run(2)),
         NFA('internal1_dup',P+run(0,24)+T+run(2)),
         NFA('internal1_convert',P+fix(0,1)+star(0,1)+run(0)+T+run(2)),
         NFA('internal1_tail_even',P+G+T+fix(0,1)+star(0,1)+run(2)),
         NFA('internal1_tail_odd',P+G+T+star(0,1)+fix(0)+run(2)),
         NFA('internal1_5dup',P+R1+T+C),
         NFA('internal1_old5done',Q+R1+T+C),
         NFA('internal1_tmp5done',Q0+R1+T+C),
         NFA('internal1_4dup',Q0+R2+T+C),
         NFA('internal1_done',Q00+R2+T+C)]
if __name__=='__main__':
 A=old()+new()+prefix()+inside0();B=inside1();n=0
 for a,b in [(a,b)for a in B for b in A+B]:
  for q in range(6):
   for cut in(False,True):
    if a is b and not cut and not q:continue
    R=coll(a,b,q,cut)
    if R is not None:print(a.name,b.name,q,cut,R,flush=True);n+=1
 print('TOTAL',n)
