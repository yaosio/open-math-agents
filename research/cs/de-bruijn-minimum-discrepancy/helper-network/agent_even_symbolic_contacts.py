from agent_even_square_symbolic import *
for odd in (0,1):
 cases,close=build(odd)
 base=smt('and',smt('>=',M,6 if not odd else 7),smt('=',smt('mod',M,2),odd),smt('<=',0,H),smt('<',H,L(m=2)))
 tested=[]
 for name,idx,qval,t0 in [('exit',0,L(c=0),3),('uniform odd',5 if odd else 1,M if odd else L(c=1),0)]:
  found=[]
  for r,ix,off,t,b,lo,hi,D in cases:
   if ix!=idx or off!=0 or t!=t0 or b!=0:continue
   cond=smt('and',base,smt('=',Q,qval),smt('<=',lo,Q),smt('<',Q,hi))
   assert check(cond)=='sat'
   expected='0'if t0==0 else smt('-',smt('ite',smt('=',H,L(m=2,c=-2)),1,0),smt('ite',smt('=',H,0),1,0))
   ans=check(smt('and',cond,smt('not',smt('=',zterms(D,H,L(c=1)),expected))))
   assert ans=='unsat',(odd,name,ans)
   found.append((r,ix))
  assert len(found)==1,(odd,name,found)
  print('parity',odd,name,'all m UNSAT negation',found,flush=True)
