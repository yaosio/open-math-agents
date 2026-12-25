"""Bounded exact multi-row family portfolio, resume only completed chunks."""
import sys,subprocess,time,re,concurrent.futures
from pathlib import Path
from math import comb
guide=sys.argv[1];k=int(sys.argv[2]);workers=int(sys.argv[3]);chunk=int(sys.argv[4]);mode=int(sys.argv[5]);start=int(sys.argv[6])if len(sys.argv)>6 else 0
N=comb(14,k);job=[(i,min(i+chunk,N))for i in range(start,N,chunk)]
prefix=f'multi-row-{Path(guide).stem}-k{k}'
def run(j):
 a,b=j;log=Path(f'{prefix}-{a:04}-{b:04}.log')
 if log.exists()and(log.read_text().splitlines()or[''])[-1].startswith('DONE '):rc=0
 else:
  with log.open('w')as f:r=subprocess.run(['timeout','240','./multi_row_reach_antichain_fast2',guide,str(k),str(a),str(b),str(mode)],stdout=f,stderr=subprocess.STDOUT)
  rc=r.returncode
 lines=log.read_text().splitlines();m=re.search(r'DONE templates (\d+) raw per template (\d+) leaf (\d+) branches (\d+) covered_subtrees (\d+) sourcecovers (\d+) cachehits (\d+) centers (\d+) skips (\d+) observed (\d+)',lines[-1])if lines else None
 return j,rc,tuple(map(int,m.groups()))if m else (0,)*10
t=time.monotonic();done=raw=leaf=centers=skips=best=0
with concurrent.futures.ThreadPoolExecutor(max_workers=workers)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in job]):
  (a,b),rc,(n,r,l,br,c,s,h,ce,sk,v)=f.result()
  if rc==0 and n==b-a:done+=n;raw+=n*r;leaf+=l;centers+=ce;skips+=sk;best=max(best,v)
  print(a,b,rc,n,'raw',raw,'total templates',done,'leaf',leaf,'centers',centers,'skips',skips,'observed',best,'wall',time.monotonic()-t,flush=True)
print('DONE',done,'of',N-start,'raw',raw,'leaf',leaf,'centers',centers,'skips',skips,'observed',best,'wall',time.monotonic()-t,flush=True)
