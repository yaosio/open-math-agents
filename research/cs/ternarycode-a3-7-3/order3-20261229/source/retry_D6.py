import sys,subprocess,time,hashlib
from pathlib import Path
from large_M_sat import generate
cadical,trim=sys.argv[1:3];limit=int(sys.argv[3]);lo=int(sys.argv[4]);hi=int(sys.argv[5]);path=Path(sys.argv[6]);mode=sys.argv[7] if len(sys.argv)>7 else 'localcap'
for line in path.read_text().splitlines()[1:]:
 c,f=map(int,line.split()[:2]);
 if not lo<=c<=hi:continue
 p=Path(generate(c,f,mode));out=p.with_suffix('.out');proof=p.with_suffix('.drat');log=p.with_suffix('.verify');t=time.monotonic()
 if out.exists() and 's UNSATISFIABLE' in out.read_text() and proof.exists():prefix='existing';rc=20
 else:
  prefix='new'
  with out.open('w') as o:rc=subprocess.run([cadical,'-t',str(limit),'-q',str(p),str(proof)],stdout=o).returncode
 elapsed=time.monotonic()-t
 if rc==20:
  t=time.monotonic()
  with log.open('w') as o:subprocess.run([trim,str(p),str(proof)],stdout=o,stderr=subprocess.STDOUT,check=False)
  verify=time.monotonic()-t;assert 's VERIFIED' in log.read_text()
  print(c,f,prefix,'VERIFIED',f'solver={elapsed:.3f}',f'checker={verify:.3f}',hashlib.sha256(p.read_bytes()).hexdigest(),hashlib.sha256(proof.read_bytes()).hexdigest(),flush=True)
 elif rc==10:print(c,f,'SAT -- independently decode/check!',flush=True);sys.exit(0)
 else:print(c,f,'UNKNOWN',f'solver={elapsed:.3f}',flush=True);proof.unlink(missing_ok=True)
