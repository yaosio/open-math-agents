# Independent second SAT engine replay for bounded DFA/NFA constraints.
# Requires python-sat; arithmetic sample audit is check_automatic_samples.py.
from pathlib import Path
import json,time
from pysat.solvers import Glucose4
import automatic_cegis as d
import automatic_nfa as n
d.Cadical195=Glucose4;n.Cadical195=Glucose4
p=Path(__file__).resolve().parent.parent
if (p/'data').exists():p=p/'data'
def data(file):
 return [tuple([r[0]]+[tuple(w) for w in r[1:]]) for r in json.load(open(p/file))]
for file,msb in [('automatic_constraints.json',False),('msb_constraints.json',True)]:
 s=d.Synth(8,True,msb)
 for e in sorted(set(data(file))):
  if e[0]!='eq':s.add(e)
 t=time.perf_counter();s.S.conf_budget(200000);r=s.S.solve_limited()
 print(file,'Glucose4',r,'seconds',time.perf_counter()-t,s.S.accum_stats(),flush=True)
 assert r is False
 s.close()
s=n.NFA(6)
for e in sorted(set(data('nfa_constraints.json'))):s.add(e)
t=time.perf_counter();s.S.conf_budget(200000);r=s.S.solve_limited()
print('nfa_constraints.json','Glucose4',r,'seconds',time.perf_counter()-t,s.S.accum_stats(),flush=True)
assert r is False
s.S.delete()
