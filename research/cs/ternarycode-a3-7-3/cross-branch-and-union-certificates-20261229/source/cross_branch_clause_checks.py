"""Try the thirteen nonshared short learned clauses in the opposite
exact full branch. A satisfying model is an actual 100-word code.
UNSAT requires independent DRAT replay; caps remain unknown."""
from pathlib import Path
import subprocess,json,time,itertools
root=Path('../scratch-cache')
base={'high':root/'high-all-subset-combined.cnf','low':Path('/tmp/a373-puncture6-low-full-two-max-master.cnf')}
lo={'high':36826,'low':61293}
def cv(x,s,d):return x if abs(x)<=729 else (1 if x>0 else -1)*(abs(x)-s+d)
def canon(p,label):return {tuple(sorted(cv(int(x),lo[label],730) for x in l.split()[:-1])) for l in open(p)}
C={k:canon(f'/tmp/a373-{k}-combined-rup.cnf',k) for k in lo}
F=list(itertools.product(range(3),repeat=7));R=[]
cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';trim='/tmp/drat-trim/drat-trim'
for label in ('low','high'):
 other='high' if label=='low' else 'low';clauses=sorted(C[other]-C[label],key=lambda q:(len(q),q))
 src=base[label].read_text().splitlines();more=Path(f'/tmp/a373-{label}-combined-rup.cnf').read_text().splitlines();n=int(src[0].split()[2]);data=src[1:]+more
 for j,cl in enumerate(clauses):
  Q=[cv(x,730,lo[label]) for x in cl];f=root/f'cross-{label}-{j}.cnf';p=str(f)+'.drat'
  f.write_text(f'p cnf {n} {len(data)+len(Q)}\n'+'\n'.join(data)+'\n'+'\n'.join(f'{-x} 0' for x in Q)+'\n')
  t=time.monotonic();r=subprocess.run([cad,'-t','30',str(f),p],capture_output=True,text=True);status='cap'
  if r.returncode==20:
   try:
    q=subprocess.run([trim,str(f),p],capture_output=True,text=True,timeout=90);status='UNSAT verified' if 'VERIFIED' in q.stdout else 'UNSAT unchecked'
   except subprocess.TimeoutExpired:status='UNSAT checker timeout'
  elif r.returncode==10:
   z={int(x) for l in r.stdout.splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0}
   W=[F[i] for i in range(2187) if i+lo[label] in z]
   assert len(W)==100 and all(sum(a!=b for a,b in zip(u,v))>=3 for u,v in itertools.combinations(W,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');status='ANSWER'
  R.append(dict(branch=label,i=j,clause=cl,status=status,seconds=time.monotonic()-t));Path('/tmp/a373-cross-branch-clause-checks.json').write_text(json.dumps(R))
  print(label,j,status,'sec',round(time.monotonic()-t,3),flush=True)
  if status=='ANSWER':sys.exit(0)
  # keep exact verified certificates only; caps have no proof.
  if status=='cap':Path(p).unlink(missing_ok=True);f.unlink(missing_ok=True)
