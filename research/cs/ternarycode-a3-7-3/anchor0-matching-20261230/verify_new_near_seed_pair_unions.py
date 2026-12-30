"""Independent graph-reduction proof replay of constructive pair unions.
The older trace solver is separate from the fast NT probe. Every UNSAT
trace is replayed verbatim by the independent bitset verifier. Capped
cases remain exploratory; no positive claim unless direct pair check.
"""
import json,sys,subprocess,tempfile,hashlib,time
from pathlib import Path
R=json.load(open(sys.argv[1]));S=[set(map(int,Path('/tmp',p).read_text().split())) for p in R['files']];out=[];start=time.monotonic()
with tempfile.TemporaryDirectory(prefix='a373-near-union-pair-replay-',dir='.'):
 pass
with tempfile.TemporaryDirectory(prefix='a373-near-union-pair-replay-',dir='.') as d:
 p=Path(d)/'pool';q=Path(d)/'trace'
 for k,r in enumerate(R['results']):
  V=sorted(S[r['i']]|S[r['j']]);assert len(V)==r['pool']<=255
  p.write_text(str(len(V))+' '+' '.join(map(str,V))+'\n')
  z=subprocess.run(['/tmp/a373-union-mis-reduce-trace','2','100',str(q)],input=p.read_text(),capture_output=True,text=True,timeout=10)
  rec=dict(i=r['i'],j=r['j'],pool=len(V),search=z.stdout.strip(),verified=False)
  if z.stdout.startswith('UNSAT'):
   v=subprocess.run([sys.executable,'source/verify_union_mis_trace.py',str(p),str(q),'100'],capture_output=True,text=True,timeout=15)
   assert v.returncode==0 and 'VERIFIED UNSAT' in v.stdout;rec['verified']=True;rec['proof']=v.stdout.strip()
  out.append(rec)
  if k%20==19:print('verified',sum(q['verified'] for q in out),'of',len(out),'sec',round(time.monotonic()-start,2),flush=True)
  if time.monotonic()-start>115:break
Path(sys.argv[2]).write_text(json.dumps(dict(files=R['files'],results=out)))
print('END verified',sum(q['verified'] for q in out),'of',len(out),flush=True)
