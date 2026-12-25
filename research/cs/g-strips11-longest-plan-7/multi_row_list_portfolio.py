"""Priority 4-row templates: both signed rows of two variables. Each job
covers arbitrary guard substitutions and all starts, with exact threshold
dominance. Explicit subset of the 1001 possible four-row masks."""
import sys,subprocess,time,re,concurrent.futures
from pathlib import Path
from itertools import combinations
guide=sys.argv[1];workers=int(sys.argv[2]);mode=int(sys.argv[3])
N=[s for s in range(1,1<<14)if s.bit_count()==4]
jobs=sorted(N.index((3<<(2*i))|(3<<(2*j)))for i,j in combinations(range(7),2))
prefix=f'four-row-two-vars-{Path(guide).stem}'
def run(a):
 log=Path(f'{prefix}-{a:04}.log')
 if Path('answer-prefix-beam.txt').exists():return a,0,0,0,0,0,0
 if log.exists()and(log.read_text().splitlines()or[''])[-1].startswith('DONE '):rc=0
 else:
  with log.open('w')as f:r=subprocess.run(['timeout','240','./multi_row_reach_prepared',guide,'4',str(a),str(a+1),str(mode),'0'],stdout=f,stderr=subprocess.STDOUT)
  rc=r.returncode
 lines=log.read_text().splitlines();m=re.search(r'DONE templates 1 raw per template (\d+) leaf (\d+) branches .*? centers (\d+) skips (\d+).*? observed (\d+)',lines[-1])if lines else None
 return a,rc,*(tuple(map(int,m.groups()))if m else (0,)*5)
t=time.monotonic();done=raw=leaf=ce=sk=best=0
with concurrent.futures.ThreadPoolExecutor(max_workers=workers)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,a)for a in jobs]):
  a,rc,r,l,c,s,v=f.result()
  if rc==0 and r:done+=1;raw+=r;leaf+=l;ce+=c;sk+=s;best=max(best,v)
  print(a,rc,r,l,'done',done,'raw',raw,'leaf',leaf,'centers',ce,'skips',sk,'observed',best,'wall',time.monotonic()-t,flush=True)
print('DONE',done,'of',len(jobs),'raw',raw,'leaf',leaf,'centers',ce,'skips',sk,'observed',best,'wall',time.monotonic()-t,flush=True)
