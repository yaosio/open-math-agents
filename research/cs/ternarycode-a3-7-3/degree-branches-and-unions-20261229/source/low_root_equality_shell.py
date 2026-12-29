"""Degree16 equality in mixed-triple lower bound: exact feasibility of
local signed weight3 shell for excess 2-factor C6 or C3+C3.
All high coords normalized sign split4+3; low coord3+3.
"""
from itertools import product,combinations
from pathlib import Path
import subprocess,time
from cnf_counter import CNF
F=[w for w in product(range(3),repeat=7) if sum(x!=0 for x in w)==3]
cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';trim='/tmp/drat-trim/drat-trim'
for name,cycles in [('C6',[(0,1,2,3,4,5)]),('2C3',[(0,1,2),(3,4,5)])]:
 E={tuple(sorted((v[i],v[(i+1)%len(v)]))) for v in cycles for i in range(len(v))}
 C=CNF(len(F));X=list(range(1,len(F)+1));C.exact_groups([[x] for x in X],16)
 for i,j in combinations(range(7),2):
  cell={(a,b):[X[k] for k,w in enumerate(F) if w[i]==a and w[j]==b] for a,b in product((1,2),repeat=2)}
  for q in cell.values():C.atmost(q,1)
  if (i,j) in E:
   for ab,q in cell.items():
    if ab==(2,2):C.atmost(q,0)
    else:C.add(*q)
  else:
   z=C.var()
   # z=1 means signed diagonal ++,--, z=0 means +-, -+.
   for ab,q in cell.items():
    active=z if ab[0]==ab[1] else -z
    C.add(-active,*q)
    for x in q:C.add(-x,active)
 for i,j in combinations(range(len(F)),2):
  if sum(a!=b for a,b in zip(F[i],F[j]))<3:C.add(-X[i],-X[j])
 fn='/tmp/a373-low-shell-'+name+'.cnf';C.dump(fn)
 q=subprocess.run([cad,'-t','30',fn,fn+'.drat'],capture_output=True,text=True);Path(fn+'.out').write_text(q.stdout+q.stderr)
 if q.returncode==10:
  v={int(x) for l in q.stdout.splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0}
  Q=[F[i] for i,x in enumerate(X) if x in v];assert len(Q)==16 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(Q,2))
  mixed=sum(sum(a!=b for a,b in zip(x,y))==3 and sum(a!=0 or b!=0 for a,b in zip(x,y))==4 for x,y in combinations(Q,2))
  assert mixed==12
  print(name,'FEASIBLE shell',mixed,'mixed triangles', [''.join(map(str,w)) for w in Q],flush=True)
 elif q.returncode==20:
  v=subprocess.run([trim,fn,fn+'.drat'],capture_output=True,text=True,timeout=60);print(name,'UNSAT','VERIFIED' in v.stdout,flush=True)
 else:print(name,'UNKNOWN',q.returncode,flush=True)
