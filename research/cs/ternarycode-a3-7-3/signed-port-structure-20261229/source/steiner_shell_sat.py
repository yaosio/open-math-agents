"""Targeted exact size-100 extension test per degree28 rooted STS orbit.
The fixed root shell is removed from search, and only compatible residual
words are variables. Timeouts explicitly not exclusions."""
from itertools import combinations,product
from pathlib import Path
import numpy as np,sys,json,subprocess,time
from cnf_counter import CNF
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8)
D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
Q=json.load(open('/tmp/a373-steiner-orbits-28.json'));cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';trim='/tmp/drat-trim/drat-trim'
P=Path('../scratch-cache');R=[];t0=time.monotonic()
for k,A in enumerate(Q):
 s=np.array([[0]*7]+A['shell'])@np.array([729,243,81,27,9,3,1])
 good=np.flatnonzero(np.all(D[:,s]>=3,axis=1));W=F[good];n=len(W);C=CNF(n);X=list(range(1,n+1))
 # Group by fixed 5-coordinate fibers (diameter <=2).
 groups=[]
 for p in product(range(3),repeat=5):
  idx=np.flatnonzero(np.all(W[:,:5]==p,axis=1))
  if len(idx):
   q=[X[j] for j in idx];C.atmost(q,1);groups.append([C.count(q,1)])
 C.exact_groups(groups,71)
 # Radius-1 packing constraints expressed as pair conflicts.
 for i in range(n):
  for j in np.flatnonzero(D[good[i],good[i+1:]]<3)+i+1:C.add(-X[i],-X[int(j)])
 f=P/f'steiner28-orbit-{k}.cnf';pf=str(f)+'.drat';C.dump(f)
 r=subprocess.run([cad,'-t',str(int(sys.argv[1])),str(f),pf],capture_output=True,text=True)
 status='cap'
 if r.returncode==20:
  try:
   q=subprocess.run([trim,str(f),pf],capture_output=True,text=True,timeout=60);status='UNSAT verified' if 'VERIFIED' in q.stdout else 'UNSAT unchecked'
  except subprocess.TimeoutExpired:status='UNSAT unchecked'
 elif r.returncode==10:
  model={int(x) for l in r.stdout.splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0}
  Z=list(s)+[int(good[i]) for i in range(n) if i+1 in model]
  assert len(Z)==100 and all(D[a,b]>=3 for a,b in combinations(Z,2))
  Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,F[w])) for w in Z)+'\n');status='ANSWER'
 print(k,A['sts'],status,'sec',round(time.monotonic()-t0,2),flush=True);R.append(dict(i=k,sts=A['sts'],status=status));Path('/tmp/a373-steiner-shell-sat.json').write_text(json.dumps(R))
 if status=='ANSWER':break
