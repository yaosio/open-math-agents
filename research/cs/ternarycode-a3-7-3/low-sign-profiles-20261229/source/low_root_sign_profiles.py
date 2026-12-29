"""Exact local shell feasibility of all 112 sign-frequency patterns in
the low branch (root degree16, six coordinates degree7, one degree6).
Minor sign counts high coords 1..3 since each signed port <=6; low0..3.
Quotient via permutation of six high coords and individual sign flips.
No failed SAT cap is an exclusion.
"""
from itertools import product,combinations,combinations_with_replacement
from pathlib import Path
import subprocess,json,time
from cnf_counter import CNF
F=[w for w in product(range(3),repeat=7) if sum(x!=0 for x in w)==3]
X=list(range(1,len(F)+1));cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';trim='/tmp/drat-trim/drat-trim'
R=[];t0=time.monotonic()
for i,minor in enumerate(product(combinations_with_replacement((1,2,3),6),range(4))):
 a=tuple(minor[0])+(minor[1],);ds=(7,)*6+(6,)
 # If any sign unused, a saturated sign in any other coordinate impossible:
 # saturated port's six triples require all twelve other signed ports.
 if a[6]==0 and 1 in a[:6]:
  R.append(dict(i=i,minor=a,status='combinatorial'));continue
 C=CNF(len(F));C.exact_groups([[x] for x in X],16)
 for j in range(7):
  C.exact([X[t] for t,w in enumerate(F) if w[j]==1],ds[j]-a[j])
  C.exact([X[t] for t,w in enumerate(F) if w[j]==2],a[j])
 for x,y in combinations(range(len(F)),2):
  if sum(v!=w for v,w in zip(F[x],F[y]))<3:C.add(-X[x],-X[y])
 fn=f'/tmp/a373-low-sign-{i}.cnf';pf=fn+'.drat';C.dump(fn)
 r=subprocess.run([cad,'-t','5',fn,pf],capture_output=True,text=True)
 if r.returncode==10:
  z={int(x) for l in r.stdout.splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0}
  W=[F[k] for k,x in enumerate(X) if x in z]
  assert len(W)==16 and all(sum(v!=w for v,w in zip(x,y))>=3 for x,y in combinations(W,2))
  assert tuple(sum(w[j]==2 for w in W) for j in range(7))==a
  assert all(sum(w[j]!=0 for w in W)==ds[j] for j in range(7))
  R.append(dict(i=i,minor=a,status='feasible',witness=[''.join(map(str,w)) for w in W]))
 elif r.returncode==20:
  try:
   v=subprocess.run([trim,fn,pf],capture_output=True,text=True,timeout=10);ok='VERIFIED' in v.stdout
  except subprocess.TimeoutExpired:ok=False
  R.append(dict(i=i,minor=a,status='UNSAT verified' if ok else 'UNSAT unchecked'))
 else:R.append(dict(i=i,minor=a,status='cap'))
 Path('/tmp/a373-low-sign-profiles.json').write_text(json.dumps(R))
 if i%10==9:print('checked',i+1,'stats',{s:sum(r['status']==s for r in R) for s in set(r['status'] for r in R)},'sec',round(time.monotonic()-t0,2),flush=True)
print('END',len(R),{s:sum(r['status']==s for r in R) for s in set(r['status'] for r in R)},'sec',round(time.monotonic()-t0,2),flush=True)
Path('/tmp/a373-low-sign-profiles.json').write_text(json.dumps(R))
