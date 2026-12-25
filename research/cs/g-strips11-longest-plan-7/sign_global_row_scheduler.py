import subprocess,concurrent.futures,time
from pathlib import Path
while 'DONE' not in Path('sign-canonical-scheduler.log').read_text().splitlines()[-1]:
 time.sleep(2)
 if Path('answer-prefix-beam.txt').exists():raise SystemExit('positive witness')
total=590831616
def run(i):
 a,b=total*i//8,total*(i+1)//8
 fn=f'sign-global-row-{i:02}.log'
 with open(fn,'w') as f:
  r=subprocess.run(['timeout','180','./sign_global_rows','paper-global-row-table.txt',str(a),str(b),'51'],stdout=f,stderr=subprocess.STDOUT)
 return i,r.returncode,Path(fn).read_text().splitlines()[-1]
s=time.monotonic()
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,i) for i in range(8)]):print(*f.result(),time.monotonic()-s,flush=True)
print('DONE',time.monotonic()-s,flush=True)
