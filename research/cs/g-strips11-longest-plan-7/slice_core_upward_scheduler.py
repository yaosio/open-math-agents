"""Exact family: delete up to k specific rules from each fixed six-variable record,
then allow arbitrary unconditional additions in either pivot slice, any start/goal and single pivot guard."""
import concurrent.futures,subprocess,time,itertools,re
from pathlib import Path
import sys
k=int(sys.argv[1]);old=int(sys.argv[2]);src=sys.argv[3:];root=Path('slice-core-upward-temp');root.mkdir(exist_ok=True)
cores=set();previous=set()
for f in src:
 A=tuple(sorted(tuple(map(int,l.split()))for l in Path(f).read_text().splitlines()))
 for i in range(k+1):
  for U in itertools.combinations(range(len(A)),i):
   u=set(U);c=tuple(e for j,e in enumerate(A)if j not in u);cores.add(c)
   if i<=old:previous.add(c)
cores=sorted(cores-previous,key=lambda a:(-len(a),a));N=len(cores)
print('TOTAL distinct literal-rule cores',N,'max deletions',k,flush=True)
# batches reduce result-log overhead; each core search independent.
def run(j):
 if Path('answer-slice-portfolio.txt').exists():return j,'SKIP',0,0
 p=root/f'core-{j:06}.rules';p.write_text(''.join(f'{a} {b}\n'for a,b in cores[j]))
 z=subprocess.run(['timeout','20','./slice_portfolio_upward',str(p),'1'],capture_output=True,text=True)
 m=re.search(r'EXACT no51 .* endpoint pairs (\d+) / (\d+)',z.stdout)
 t=re.search(r'eligible ordered pairs (\d+) endpoint pairs (\d+)',z.stdout)
 if 'FOUND' in z.stdout:
  Path('slice-core-found.log').write_text(str(j)+'\n'+z.stdout);return j,'FOUND',0,0
 p.unlink()
 return j,'EXACT' if z.returncode==0 and m and int(m[1])==int(m[2]) else 'UNKNOWN',int(t[1])if t else 0,int(t[2])if t else 0
start=time.monotonic();done=0;pairs=0;ends=0
with concurrent.futures.ThreadPoolExecutor(max_workers=1)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in range(N)]):
  j,s,p,e=f.result()
  if s=='EXACT':done+=1;pairs+=p;ends+=e
  print(j,s,p,e,'total',done,'pairs',pairs,'ends',ends,'wall',time.monotonic()-start,flush=True)
print('DONE total',done,'of',N,'pairs',pairs,'endpoint pairs',ends,'seconds',time.monotonic()-start,flush=True)
