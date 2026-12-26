"""Export all exact unbounded Presburger obligations in standard SMT-LIB."""
from agent_even_square_symbolic import *
def queries(odd):
 cases,close=build(odd);base=smt('and',smt('>=',M,6 if not odd else 7),smt('=',smt('mod',M,2),odd),smt('<=',0,H),smt('<',H,L(m=2)))
 yield 'closure',smt('and',base,smt('not',smt('=',zterms(close,H,L(c=1)),0)))
 for idx,(r,ix,off,t,b,lo,hi,D)in enumerate(cases):
  cond=smt('and',base,smt('<=',lo,Q),smt('<',Q,hi),smt('=',smt('mod',smt('-',Q,lo),2),off))
  d1=zterms(D,H,L(c=1));dl=zterms(D,H,ELL)
  up=[smt('>',smt('+',1,d1),smt('-',L(m=2,c=-1),v))for v in mandatory(t,b,H,L(c=1),True)]
  yield f'case {idx} round {r} block {ix} offset {off} tag {t} side {b} singleton',smt('and',cond,smt('or',smt('<',d1,-1),*up))
  lows=[smt('<',smt('+',dl,v),0)for v in mandatory(t,b,H,ELL)]
  yield f'case {idx} round {r} block {ix} offset {off} tag {t} side {b} interval',smt('and',cond,smt('<=',2,ELL),smt('<=',ELL,L(m=2,c=-2)),smt('or',*lows))
 for name,idx,qval,t0 in [('exit',0,L(c=0),3),('uniform-odd',5 if odd else 1,M if odd else L(c=1),0)]:
  for r,ix,off,t,b,lo,hi,D in cases:
   if ix!=idx or off!=0 or t!=t0 or b!=0:continue
   cond=smt('and',base,smt('=',Q,qval),smt('<=',lo,Q),smt('<',Q,hi))
   expected='0'if t0==0 else smt('-',smt('ite',smt('=',H,L(m=2,c=-2)),1,0),smt('ite',smt('=',H,0),1,0))
   yield name,smt('and',cond,smt('not',smt('=',zterms(D,H,L(c=1)),expected)))
for odd in (0,1):
 Q=list(queries(odd));name=f'agent-even-square-parity{odd}.smt2'
 with open(name,'w')as f:
  f.write('; All queries are counterexamples to the proposed local square formulas. Expected UNSAT for each.\n')
  f.write(BASE.replace('(set-option :timeout 10000)',''))
  for label,expr in Q:
   f.write(f'\n; {label}\n(push 1)\n(assert {expr})\n(check-sat)\n(pop 1)\n')
  f.write('(exit)\n')
 print(name,len(Q),'queries')
