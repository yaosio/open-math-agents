"""Independent bounded rerun of the five local profile cases not yet classified."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
import subprocess,json
src=Path('/tmp/a373-low-sign-core-base.cnf').read_text().splitlines()
_,_,nv,nc=src[0].split();C=src[1:]
cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';trim='/tmp/drat-trim/drat-trim'
I={int(a):list(map(int,b)) for a,*b in map(str.split,open('/tmp/a373-low-sign-core-instances.txt'))}
F=[w for w in product(range(3),repeat=7) if sum(x!=0 for x in w)==3]
profiles=[a+(b,) for a,b in product(combinations_with_replacement((1,2,3),6),range(4))]
R=[]
for k in (61,62,84,85,88):
 a=I[k];f=Path('../scratch-cache')/f'low-sign-cap-{k}.cnf';p=str(f)+'.drat'
 f.write_text(f'p cnf {nv} {int(nc)+len(a)}\n'+'\n'.join(C)+'\n'+'\n'.join(f'{x} 0' for x in a)+'\n')
 r=subprocess.run([cad,'-t','60',str(f),p],capture_output=True,text=True)
 status='cap';W=[]
 if r.returncode==20:
  d=subprocess.run([trim,str(f),p],capture_output=True,text=True,timeout=60)
  status='UNSAT verified' if 'VERIFIED' in d.stdout else 'UNSAT unchecked'
 elif r.returncode==10:
  z={int(x) for l in r.stdout.splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0}
  W=[F[i] for i in range(len(F)) if i+1 in z]
  assert len(W)==16 and all(sum(a!=b for a,b in zip(u,v))>=3 for u,v in combinations(W,2))
  assert tuple(sum(w[i]==2 for w in W) for i in range(7))==profiles[k]
  assert [sum(w[i]!=0 for w in W) for i in range(7)]==[7]*6+[6]
  status='feasible'
 print(k,status,flush=True);R.append(dict(i=k,minor=profiles[k],status=status,witness=W))
 Path('/tmp/a373-low-sign-finish-caps.json').write_text(json.dumps(R))
