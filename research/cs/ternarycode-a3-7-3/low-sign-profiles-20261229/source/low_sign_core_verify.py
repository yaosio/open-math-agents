"""Independently replay each assumption core with unit clauses and DRAT."""
from pathlib import Path
import subprocess,json
src=Path('/tmp/a373-low-sign-core-base.cnf').read_text().splitlines()
_,_,nv,nc=src[0].split();C=src[1:]
cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';trim='/tmp/drat-trim/drat-trim'
L={int(a): (int(b),int(c)) for a,b,c in map(str.split,open('/tmp/a373-low-sign-core-selectors.txt'))}
R=[]
for i,line in enumerate(open('/tmp/a373-low-sign-cores.txt')):
 k,*a=map(int,line.split());assert k==len(a)
 f=f'/tmp/a373-low-sign-core-proof-{i}.cnf';p=f+'.drat'
 Path(f).write_text(f'p cnf {nv} {int(nc)+k}\n'+'\n'.join(C)+'\n'+'\n'.join(f'{x} 0' for x in a)+'\n')
 r=subprocess.run([cad,'-t','30',f,p],capture_output=True,text=True)
 ok=False
 if r.returncode==20:
  d=subprocess.run([trim,f,p],capture_output=True,text=True,timeout=30);ok='VERIFIED' in d.stdout
 print(i,[L[x] for x in a],r.returncode,ok,flush=True)
 R.append(dict(core=[L[x] for x in a],verified=ok))
Path('/tmp/a373-low-sign-core-verified.json').write_text(json.dumps(R))
