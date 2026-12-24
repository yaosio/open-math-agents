"""Resumable local verification of independent generated batch
modules. Successful modules must have a clean kernel check and no
unexpected axiom marker. Failure stops its worker for diagnosis."""
import json,sys,pathlib,subprocess,time,re
kind=sys.argv[1];start=int(sys.argv[2]);stop=int(sys.argv[3])
m=json.load(open('Exact'+kind+'ChunkManifest.json'))
root=pathlib.Path.cwd();report=root/f'exact-{kind.lower()}-worker-{start:04d}.log'
for x in m[start:stop]:
 name=x['module'];log=root/(name+'.check.log');out=root/(name+'.olean')
 if out.exists()and log.exists()and 'CHECK_EXIT 0' in log.read_text():continue
 t=time.monotonic()
 with log.open('w')as f:
  rc=subprocess.run(['./runlean-2500.sh','-o',str(out),str(root/(name+'.lean'))],stdout=f,stderr=subprocess.STDOUT).returncode
  f.write(f'\nCHECK_EXIT {rc}\n')
 ss=log.read_text()
 if rc or 'error:' in ss or 'sorryAx' in ss:
  with report.open('a')as f:f.write(f'FAIL {name} {time.monotonic()-t:.3f}s code {rc}\n')
  print('FAIL',name,rc,flush=True);sys.exit(1)
 with report.open('a')as f:f.write(f'PASS {name} {time.monotonic()-t:.3f}s {x["count"]} batches\n')
 print('PASS',name,round(time.monotonic()-t,3),'s',flush=True)
