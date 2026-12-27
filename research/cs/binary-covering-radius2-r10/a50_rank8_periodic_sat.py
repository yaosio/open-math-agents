import sys,time,itertools,json
sys.path.insert(0,'/tmp/a49-pysat')
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
W={x for x in range(128)if not __import__('functools').reduce(lambda a,b:a^b,[i+1 for i in range(7)if x>>i&1],0)}
T={0,1,2,4,8,16,32,64};D={a^b for a in T for b in T}|W
req=sorted(set(range(128))-D);assert len(W)==16 and len(req)==84
for h in (1,3):
 pool=IDPool(start_from=129);start=time.monotonic()
 with Solver(name='gluecard4')as s:
  s.add_atmost(list(range(1,129)),18)
  s.add_atmost(list(range(-128,0)),110)
  s.add_clause([1]);s.add_clause([h+1])
  for x in range(128):s.add_clause([1+(x^t)for t in T])
  for d in req:
   L=[]
   for x in range(128):
    y=x^d
    if x>=y:continue
    z=pool.id();L.append(z);s.add_clause([-z,x+1]);s.add_clause([-z,y+1])
   s.add_clause(L)
  s.conf_budget(200000)
  ok=s.solve_limited();print('h',h,'result',ok,'sec',round(time.monotonic()-start,2),'stats',s.accum_stats(),flush=True)
  if ok:
   C=sorted(i-1 for i in s.get_model()if 0<i<=128)
   assert len(C)==18 and {a^b for a in C for b in T}==set(range(128)) and D|{a^b for a in C for b in C}==set(range(128))
   print('PROJECTED',h,C,flush=True);json.dump(C,open(f'a50-rank8-periodic-projected-{h}.json','w'))
