"""Exact fixed occupancy slope-relaxation test; measure against previously refuted candidates."""
from projected_edge_slope_master import F,D,N
from itertools import combinations
from cnf_counter import CNF
from pathlib import Path
import json,time,sys,subprocess
def build(Q):
 C=CNF(0);X={tuple(sorted((i,j))):C.var() for i in Q for j in N[i]&Q if i<j}
 def e(a,b):return X[tuple(sorted((a,b)))]
 for i in Q:
  for q in combinations(N[i]&Q,3):
   C.add(*[e(i,j) for j in q]);C.add(*[-e(i,j) for j in q])
 for a in Q:
  for b in N[a]&Q:
   for c in N[a]&N[b]&Q:
    p,q,r=e(a,b),e(b,c),e(a,c);C.add(-p,q);C.add(p,-q);C.add(-p,r);C.add(p,-r)
 for a in Q:
  for b in N[a]&Q:
   for c in (N[b]&Q)-{a}:
    for d in (N[c]&Q)-{a,b}:
     if D[a][d]<=2:
      q=[e(a,b),e(b,c),e(c,d)];C.add(*q);C.add(*[-x for x in q])
 for a,b in combinations(Q,2):
  if D[a][b]==2:
   p=N[a]&N[b]&Q
   if len(p)==2:
    x,y=p
    for u,v,w in [(a,x,y),(b,x,y),(x,a,b),(y,a,b)]:
     q,r=e(u,v),e(u,w);C.add(q,r);C.add(-q,-r)
 return C
if __name__=='__main__':
 cad,trim=sys.argv[1:3];records=[]
 for tag in ('compact','atlas8'):
  p=Path(f'/tmp/a373-global-projected-{tag}-benders-manifest.json')
  if not p.exists():continue
  for j,r in enumerate(json.load(open(p))):
   Q=set(r['selected']);assert len(Q)==100
   C=build(Q);f=Path(f'/tmp/a373-edge-slope-bench-{tag}-{j}.cnf');C.dump(f);t=time.monotonic()
   pr=f.with_suffix('.drat');out=f.with_suffix('.out');v=f.with_suffix('.verify')
   with out.open('w') as z:rc=subprocess.run([cad,'-q','-t','5',str(f),str(pr)],stdout=z).returncode
   sec=time.monotonic()-t
   if rc==20:
    with v.open('w') as z:subprocess.run([trim,str(f),str(pr)],stdout=z,stderr=subprocess.STDOUT)
    assert 's VERIFIED' in v.read_text()
   records.append(dict(tag=tag,index=j,rc=rc,seconds=sec,verified=rc==20,vars=C.n,clauses=len(C.C)))
 print('total',len(records),'exact slope UNSAT',sum(r['verified'] for r in records),'seconds',sum(r['seconds'] for r in records));json.dump(records,open('/tmp/a373-edge-slope-benchmark.json','w'))
