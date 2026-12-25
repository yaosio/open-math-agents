import concurrent.futures, subprocess,sys,time,re
from pathlib import Path
base,prefix,workers=sys.argv[1],sys.argv[2],int(sys.argv[3])
rank=[]
for source in sys.argv[4:]:
 for l in Path(source).read_text().splitlines():
  m=re.match(r'topology (\d+) tested (\d+) best (\d+) total',l)
  if m:rank.append((int(m[3]),int(m[1])))
order=[i for _,i in sorted(rank,reverse=True) if i]
assert len(order)==len(set(order))
start=time.monotonic()
print('ORDER',order,flush=True)
def run(i):
 out=Path(f'{prefix}-{i:03d}.log')
 if Path('answer-prefix-beam.txt').exists():return i,'CANCELLED',0,0
 if out.exists() and 'DONE topologies' in out.read_text():return i,'EXACT_REUSED',0,0
 with out.open('w') as f:
  try:
   r=subprocess.run(['./sign_profile_topology_any',base,str(i),str(i+1),'51','1'],stdout=f,stderr=subprocess.STDOUT,timeout=180,check=True)
  except subprocess.TimeoutExpired:return i,'UNKNOWN_TIMEOUT',0,0
 s=out.read_text()
 if 'FOUND' in s:return i,'FOUND',0,51
 m=re.search(r'DONE topologies \d+ \d+ tested (\d+) best (\d+) seconds ([\d.]+)',s)
 if not m:return i,'UNKNOWN',0,0
 return i,'EXACT',int(m[1]),int(m[2])
total=0;completed=0;best=0
with concurrent.futures.ThreadPoolExecutor(max_workers=workers)as pool:
 for fut in concurrent.futures.as_completed([pool.submit(run,i)for i in order]):
  i,status,n,b=fut.result();total+=n;best=max(best,b);completed+=status.startswith('EXACT')
  print(i,status,n,b,'exact',completed,'total',total,'best',best,'elapsed',time.monotonic()-start,flush=True)
print('DONE',completed,'/',len(order),'total',total,'best',best,'elapsed',time.monotonic()-start,flush=True)
