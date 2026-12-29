import hashlib,subprocess,json,time,sys
from pathlib import Path
base=Path('/tmp/a373-unrestricted-board-3')
cad=sys.argv[1];trim=sys.argv[2]
geom=Path(str(base)+'.sign.cnf').read_text().splitlines();n=int(geom[0].split()[2]);clauses=geom[1:]
slots=json.load(open(str(base)+'.slots'));R={x:s for s,x,v in slots}
rows=[]
for kind in ['milp','rules']:
 for i in range(20):
  p=Path(str(base)+f'.{kind}-sub-{i}.cnf');co=p.with_suffix('.core');ver=p.with_suffix('.verify')
  if not co.exists() or not ver.exists() or 's VERIFIED' not in ver.read_text():continue
  # Positive units of proof core that are slot variables; ignore negatives.
  units={int(l.split()[0]) for l in co.read_text().splitlines()[1:] if len(l.split())==2}
  core=sorted(units&R.keys())
  fn=p.with_suffix('.positive.cnf');out=fn.with_suffix('.out');proof=fn.with_suffix('.drat');log=fn.with_suffix('.verify')
  fn.write_text(f'p cnf {n} {len(clauses)+len(core)}\n'+'\n'.join(clauses+[f'{x} 0' for x in core])+'\n')
  t=time.monotonic()
  with out.open('w') as o:rc=subprocess.run([cad,'-q','-t','8',str(fn),str(proof)],stdout=o).returncode
  st=time.monotonic()-t
  if rc==20:
   t=time.monotonic()
   with log.open('w') as o:subprocess.run([trim,str(fn),str(proof)],stdout=o,stderr=subprocess.STDOUT)
   assert 's VERIFIED' in log.read_text();print(kind,i,'core',len(core),'positive-only VERIFIED',round(st,3),round(time.monotonic()-t,3),flush=True)
   rows.append(dict(kind=kind,i=i,core=core,cnf=hashlib.sha256(fn.read_bytes()).hexdigest(),proof=hashlib.sha256(proof.read_bytes()).hexdigest()))
  else:print(kind,i,'core',len(core),'UNKNOWN',round(st,3),flush=True)
Path('/tmp/a373-unrestricted-core-replay.json').write_text(json.dumps(rows,indent=2)+'\n')
