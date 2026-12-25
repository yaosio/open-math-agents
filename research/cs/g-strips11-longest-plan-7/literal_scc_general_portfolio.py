"""Exact count or threshold-51 solve for an SCC size 6/3/5 topology file.
No same-SCC complement pairs. Every completed shard has a DONE line."""
from pathlib import Path
import concurrent.futures,subprocess,time,re,sys
profile=sys.argv[1]; stage=sys.argv[2]; workers=int(sys.argv[3]);chunk=int(sys.argv[4])
prefix=f'literal-scc-{profile}'
with open(prefix+'-n7.txt') as f:n,N=map(int,f.readline().split())
jobs=[(a,min(N,a+chunk))for a in range(0,N,chunk)]
def run(j):
 a,b=j;log=Path(f'{prefix}-{stage}-{a:06}-{b:06}.log')
 if not log.exists() or not log.read_text().splitlines() or not log.read_text().splitlines()[-1].startswith('DONE '):
  with log.open('w')as f:r=subprocess.run(['timeout','240','./literal_scc_general_centers',prefix+'-n7.txt','51',str(int(stage=='count')),'1',str(a),str(b),sys.argv[5],sys.argv[6]],stdout=f,stderr=subprocess.STDOUT)
  rc=r.returncode
 else:rc=0
 lines=log.read_text().splitlines();m=re.search(r'DONE topologies .* orientations (\d+) evaluated (\d+) observed best (\d+) centers (\d+) skips (\d+)',lines[-1])if lines else None
 return j,rc,tuple(map(int,m.groups()))if m else (0,0,0,0,0)
t=time.monotonic();total=done=centers=skips=best=0
with concurrent.futures.ThreadPoolExecutor(max_workers=workers)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in jobs]):
  j,rc,(c,e,v,h,s)=f.result()
  if rc==0 and c and (stage=='count' or e==c):total+=c;done+=j[1]-j[0];centers+=h;skips+=s;best=max(best,v)
  print(*j,rc,c,e,'total',total,'types',done,'centers',centers,'skips',skips,'best',best,'wall',time.monotonic()-t,flush=True)
print('DONE total',total,'types',done,'of',N,'centers',centers,'skips',skips,'max observed',best,'wall',time.monotonic()-t)
