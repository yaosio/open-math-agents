"""One-shot combined coverage from independently generated structural templates."""
import itertools,json,sys,time
from pathlib import Path
from pysat.solvers import Solver
import cover12 as c
case=sys.argv[1];out=sys.argv[2];r=Path('tt3/results');lat=set();mat=set()
for p in r.glob('12-*.json'):
 try:j=json.load(open(p))
 except:continue
 for t in j.get('templates',[]):
  if len(t)==16:lat.add(tuple(sorted(t)))
  elif len(t)==17:mat.add(tuple(sorted(t)))
print('bank',len(lat),len(mat),flush=True)
clauses=list(c.base(c.normalized(case)))
for t in sorted(lat):
 z=[67+x for x in t];clauses.extend([z[:i]+z[i+1:] for i in range(16)])
for t in sorted(mat):clauses.append([67+x for x in t])
print('clauses',len(clauses),flush=True);start=time.monotonic()
with Solver(name='kissat404',bootstrap_with=clauses) as s:
 ok=s.solve();print('SAT' if ok else 'UNSAT',case,time.monotonic()-start,s.accum_stats(),flush=True)
 if ok:
  m=s.get_model();v=sum((m[i]>0)<<i for i in range(66));Path(out+'.miss').write_text(str(v))
 else:
  Path(out).write_text(json.dumps({'case':case,'status':'UNSAT','latin':[list(t) for t in sorted(lat)],'match':[list(t) for t in sorted(mat)]},separators=(',',':')))
