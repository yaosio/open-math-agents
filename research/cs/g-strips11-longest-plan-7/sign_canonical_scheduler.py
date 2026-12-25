import subprocess,concurrent.futures,time
from pathlib import Path
start=time.monotonic()
while 'DONE' not in Path('sign-oneunbalanced-scheduler.log').read_text().splitlines()[-1]:
 time.sleep(2)
 if Path('answer-prefix-beam.txt').exists():raise SystemExit('positive witness')
def run(i):
 a,b=2520*i,2520*(i+1)
 fn=f'sign-canon-balanced-{i:02}.log'
 with open(fn,'w') as f:
  r=subprocess.run(['timeout','180','./sign_profile_topology_canonical','paper-base.rules','0','1','51','0',str(a),str(b),'7','0','1'],stdout=f,stderr=subprocess.STDOUT)
 return i,r.returncode,Path(fn).read_text().splitlines()[-1]
s=time.monotonic()
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,i) for i in range(8)]):print(*f.result(),time.monotonic()-s,flush=True)
print('DONE',time.monotonic()-s,'total watcher',time.monotonic()-start,flush=True)
