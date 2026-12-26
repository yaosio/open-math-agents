"""Rich prefix-zero exits: exact overlap checks, arbitrary lengths."""
from agent_k6_trailing_routes import *
def prefix():
 T=fix(4,5)+run(0)+fix(4)+run(0)+fix(1)+binary()+fix(0)
 T0=fix(5)+run(0)+fix(4)+run(0)+fix(1)+binary()+fix(0)
 G=fix(*([0,1]*40))+star(0,1)+run(0,0,1)
 P=fix(2,5)+run(3,2,17)
 return [NFA('prefix_tag',fix(2,5)+run(3,0,17)+run(0,24)+T0+run(2,0,119)),
         NFA('prefix_dup',P+run(0,24)+T+run(2,0,119)),
         NFA('prefix_convert',P+fix(0,1)+star(0,1)+run(0)+T+run(2,0,119)),
         NFA('prefix_tail_even',P+G+T+fix(0,1)+star(0,1)+run(2,0,119)),
         NFA('prefix_tail_odd',P+G+T+star(0,1)+fix(0)+run(2,0,119)),
         NFA('prefix_done',fix(2,0)+run(3,2,17)+G+T+star(0,1)+run(0,0,1))]
if __name__=='__main__':
 A=old()+new();B=prefix();n=0
 for a,b in [(a,b)for a in B for b in A+B]:
  for q in range(6):
   for cut in(False,True):
    if a is b and not cut and not q:continue
    R=coll(a,b,q,cut)
    if R is not None:print(a.name,b.name,q,cut,R,flush=True);n+=1
 print('TOTAL',n)
