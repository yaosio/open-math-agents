"""Rich zero-run after original 5 before original4."""
from agent_k6_prefix_routes import *
def inside0():
 # original T1=0^p 4 0^q 1 B
 T0=fix(4)+run(0)+fix(1)+binary()+fix(0)
 T=fix(4,4)+run(0)+fix(1)+binary()+fix(0)
 P0=fix(2)+run(0,0,119)+fix(5,5)
 P=P0+run(3,2,17)
 G=fix(*([0,1]*40))+star(0,1)+run(0,0,1)
 R=fix(*([0,1]*5))+fix(5,1)+fix(*([0,1]*34))+star(0,1)+run(0,0,1)
 C=star(0,1)+run(0,0,1)
 Q=fix(2)+run(0,0,119)+fix(0,5)+run(3,2,17)
 Q0=fix(2)+run(0,0,119)+fix(0,0)+run(3,2,17)
 return [NFA('internal0_tag',P0+run(3,0,17)+run(0,24)+T0+run(2,0,119)),
         NFA('internal0_dup',P+run(0,24)+T+run(2,0,119)),
         NFA('internal0_convert',P+fix(0,1)+star(0,1)+run(0)+T+run(2,0,119)),
         NFA('internal0_tail_even',P+G+T+fix(0,1)+star(0,1)+run(2,0,119)),
         NFA('internal0_tail_odd',P+G+T+star(0,1)+fix(0)+run(2,0,119)),
         NFA('internal0_5dup',P+R+T+C),
         NFA('internal0_old5done',Q+R+T+C),
         NFA('internal0_done',Q0+R+T+C)]
if __name__=='__main__':
 A=old()+new()+prefix();B=inside0();n=0
 for a,b in [(a,b)for a in B for b in A+B]:
  for q in range(6):
   for cut in(False,True):
    if a is b and not cut and not q:continue
    R=coll(a,b,q,cut)
    if R is not None:print(a.name,b.name,q,cut,R,flush=True);n+=1
 print('TOTAL',n)
