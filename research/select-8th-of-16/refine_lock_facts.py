"""Counterexample-guided refinement of the conditional lock abstraction.
Given direct failures, seek independently checkable stronger projected
bounds only for missing locks. Do not treat abstraction failure as
a counterexample to the original theorem.
"""
import ast,json,sys,collections
from pathlib import Path
from locked_pool import projected
from locked_capacity_game import capacity
from fast_projection import guard
from forward_lower import same
from max_deletion_constraints import lb
facts=json.load(open('lock-extra-lower.json')) if Path('lock-extra-lower.json').exists() else []
n0=len(facts);tests=collections.Counter();new=[]
for log in sys.argv[1:]:
 text=Path(log).read_text()
 lines=[l for l in text.splitlines() if l.startswith('direct abstraction failures ')]
 if not lines:continue
 for fail in ast.literal_eval(lines[-1].split('direct abstraction failures ',1)[1]):
  b=fail['budget']-1
  for P,L in zip(fail['children'],fail['children locks']):
   P=tuple(P);old=capacity(P,L)
   for i in range(8):
    if L>>i&1 or P[2*i+1]:continue
    Q,k=projected(P,2*i+1)
    if lb(Q,k)>=b or any(v>=b and same(Q,k,tuple(R),j) for R,j,v,w in facts):
     L|=1<<i;continue
    tests['tested']+=1
    ok,w=guard(Q,k,b-1,4,True)
    if not ok:continue
    tests['new projection facts']+=1;facts.append([Q,k,b,w]);new.append([Q,k,b,w]);L|=1<<i
   print(log,'capacity',old,'->',capacity(P,L),'locks',L,flush=True)
json.dump(facts,open('lock-extra-lower.json','w'),indent=1)
print('facts',n0,'->',len(facts),'tests',dict(tests),flush=True)
