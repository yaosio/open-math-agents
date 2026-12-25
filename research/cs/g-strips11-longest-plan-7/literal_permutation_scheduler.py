import concurrent.futures, subprocess,time
from pathlib import Path
# The 75-topology portfolio should finish shortly; wait for its exact scheduler.
while 'DONE coverage' not in Path('sign-global-topology-scheduler.log').read_text().splitlines()[-1]:
 time.sleep(1)
 if Path('answer-prefix-beam.txt').exists():raise SystemExit('positive witness')
jobs=[(5,0,999),(6,0,999)]+[(7,i,min(i+5,34))for i in range(0,34,5)]
def run(j):
 n,a,b=j;fn=f'literal-perm-{n}-{a:02}-{b:02}.log'
 with open(fn,'w') as f:r=subprocess.run(['timeout','300','./literal_permutation_search',str(n),'51','0','1',str(a),str(b)],stdout=f,stderr=subprocess.STDOUT)
 return j,r.returncode,Path(fn).read_text().splitlines()[-1]
s=time.monotonic()
with concurrent.futures.ThreadPoolExecutor(max_workers=8)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in jobs]):print(*f.result(),time.monotonic()-s,flush=True)
print('DONE',time.monotonic()-s,flush=True)
