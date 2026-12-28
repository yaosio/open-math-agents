import itertools,sys,time,json
from pathlib import Path
from pysat.solvers import Solver
import cover12 as c
case=sys.argv[1];T={t:i for i,t in enumerate(c.T)};clauses=list(c.base(c.normalized(case)));parts=[]
for a0 in itertools.combinations(range(1,12),3):
 a=(0,)+a0;r=sorted(set(range(12))-set(a))
 for b0 in itertools.combinations(r[1:],3):
  b=(r[0],)+b0;z=sorted(set(r)-set(b));parts.append([67+T[t] for g in (a,b,z) for t in itertools.combinations(g,3)])
assert len(parts)==5775;clauses+=parts
start=time.monotonic()
with Solver(name='cadical195',bootstrap_with=clauses) as s:
 ok=s.solve();print(case,'SAT' if ok else 'UNSAT',time.monotonic()-start,s.accum_stats(),flush=True)
 if ok:
  m=s.get_model();v=sum((m[i]>0)<<i for i in range(66));print(v,flush=True);Path(f'tt3/results/no3factor-{case}.txt').write_text(str(v))
