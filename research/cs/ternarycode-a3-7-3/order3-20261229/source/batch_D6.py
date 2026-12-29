"""Bounded exact screen of all 83 D6 representatives, independently replay each UNSAT certificate."""
import sys,subprocess,time,os,hashlib
from pathlib import Path
from large_M_sat import generate
cadical=sys.argv[1];trim=sys.argv[2];limit=int(sys.argv[3]) if len(sys.argv)>3 else 3;lo=int(sys.argv[4]) if len(sys.argv)>4 else 201;hi=int(sys.argv[5]) if len(sys.argv)>5 else 283
for c in range(lo,hi+1):
 for f in (1,4,7):
  p=Path(f'/tmp/a373-largeM-{c}-{f}-grouped.cnf');out=p.with_suffix('.out');proof=p.with_suffix('.drat');log=p.with_suffix('.verify')
  if out.exists() and 's UNSATISFIABLE' in out.read_text() and proof.exists():
   prefix='existing';rc=20;elapsed=0
  else:
   prefix='new';generate(c,f,'grouped');t=time.monotonic()
   with out.open('w') as o:rc=subprocess.run([cadical,'-t',str(limit),'-q',str(p),str(proof)],stdout=o).returncode
   elapsed=time.monotonic()-t
  if rc==20:
   t=time.monotonic()
   with log.open('w') as o:subprocess.run([trim,str(p),str(proof)],stdout=o,stderr=subprocess.STDOUT,check=False)
   verify=time.monotonic()-t;ok='s VERIFIED' in log.read_text();assert ok
   print(c,f,prefix,'VERIFIED',f'solver={elapsed:.3f}',f'checker={verify:.3f}',hashlib.sha256(p.read_bytes()).hexdigest(),hashlib.sha256(proof.read_bytes()).hexdigest(),flush=True)
  elif rc==10:
   print(c,f,'SAT -- independently decode and check original distances before claiming result',flush=True);sys.exit(0)
  else:
   print(c,f,'UNKNOWN',f'solver={elapsed:.3f}',flush=True)
   proof.unlink(missing_ok=True)
