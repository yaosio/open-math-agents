"""Exact ascending repair radii for a specific independently distinct
near100 seed. Each radius needs checked UNSAT before advancing.
Independent synchronous replay of edge kernel + residual DRAT proof.
No result on capped or failed replay. This explores one seed, not all
codes. Proof hashes and logs retained; compress raw proofs.
"""
import sys,json,time,subprocess,gzip,hashlib,itertools as I
from pathlib import Path
S=Path(sys.argv[1]);rmax=int(sys.argv[2]);out=Path(sys.argv[3]);out.mkdir(parents=True,exist_ok=True)
W=list(map(int,S.read_text().split()));assert len(W)==len(set(W))==100
P=list(I.product(range(3),repeat=7));hd=lambda a,b:sum(x!=y for x,y in zip(P[a],P[b]))
bad=[(a,b) for a,b in I.combinations(W,2) if hd(a,b)<3];assert len(bad)==1
for x in set(range(2187))-set(W):
 if all(hd(x,a)>=3 for a in W):
  Q=list(set(W)-{bad[0][0]})+[x];assert len(Q)==100 and all(hd(a,b)>=3 for a,b in I.combinations(Q,2))
  Path('/tmp/a373-new-anchor-defect-answer.txt').write_text('\n'.join(''.join(map(str,P[w])) for w in Q)+'\n');print('ACTUAL SAT ZERO-DEFECT OUTSIDER',flush=True);sys.exit(0)
start=int(sys.argv[4]) if len(sys.argv)>4 else 1
res=[x for x in json.load(open(out/'results.json')) if x['budget']<start] if start>1 else []
assert len(res)==start-1 and all(x['budget']==i+1 and x['status']==20 and x['verified'] for i,x in enumerate(res))
cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';trim='/tmp/drat-trim/drat-trim'
for r in range(start,rmax+1):
 import shutil
 if shutil.disk_usage(out).free<40*1024**2:print('disk reserve reached',flush=True);break
 t=time.monotonic();K=out/f'kernel{r}.txt';C=out/f'r{r}.cnf'
 producer='/tmp/a373-defect-repair-edge-kernel'+('-v2' if r>=10 else '')
 verifier='/tmp/a373-verify-defect-edge-'+('v2' if r>=10 else 'v1')
 with S.open() as f,(out/f'kernel{r}.log').open('w') as log:subprocess.run([producer,str(r),str(K)],stdin=f,stdout=log,stderr=log,check=True)
 with S.open() as f,(out/f'kernel{r}-independent.log').open('w') as log:subprocess.run([verifier,str(r),str(K)],stdin=f,stdout=log,check=True)
 ret=subprocess.run([sys.executable,'source/defect_repair_edge_kernel_sat_gzip.py',str(S),str(r),str(K),str(C),cad,trim,'120' if r>=10 else '30'],capture_output=True,text=True)
 print(ret.stdout,flush=True)
 if ret.returncode:print('ERROR',ret.stderr,flush=True);break
 d=json.load(open(C.with_suffix('.json')));d['elapsed']=time.monotonic()-t;res.append(d);(out/'results.json').write_text(json.dumps(res));print('BOUND',r,'status',d['status'],'verified',d['verified'],'total',d['elapsed'],flush=True)
 if d['status']==10:break
 if d['status']!=20 or not d['verified']:break
 p=C.with_suffix('.drat')
 if p.exists():
  g=p.with_suffix('.drat.gz')
  with p.open('rb') as f,gzip.open(g,'wb') as z:
   import shutil;shutil.copyfileobj(f,z)
  assert hashlib.sha256(gzip.open(g,'rb').read()).hexdigest()==d['proof_sha256'];p.unlink()
 C.unlink()
print('END',len(res),flush=True)
