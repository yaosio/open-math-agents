"""Exact partial-functional portfolio with independent per-shard caps."""
import sys,subprocess,time,re,concurrent.futures
from pathlib import Path
K=int(sys.argv[1]);workers=int(sys.argv[2]);N=int(Path(f'functional-partial{K}-n14.txt').open().readline().split()[1])
begin=int(sys.argv[3])if len(sys.argv)>3 else 0;end=min(N,int(sys.argv[4]))if len(sys.argv)>4 else N
jobs=[];a=begin
while a<end:
 k=128 if a<20000 else 512 if a<90000 else 2048
 b=min(end,a+k);jobs.append((a,b));a=b
def run(j):
 a,b=j;f=Path(f'functional-partial{K}-solve-{a:06}-{b:06}.log')
 if f.exists() and (f.read_text().splitlines()or[''])[-1].startswith('DONE '):rc=0
 else:
  with f.open('w')as o:r=subprocess.run(['timeout','240','./functional_partial_causal',f'functional-partial{K}-n14.txt',str(a),str(b),'6'],stdout=o,stderr=subprocess.STDOUT)
  rc=r.returncode
 l=f.read_text().splitlines();m=re.search(r'DONE matches (\d+) coarse (\d+) fine (\d+) evaluated (\d+) unanchored (\d+) certcalls (\d+) symbolicfirst (\d+) windowcuts (\d+) observed (\d+) centers (\d+) skips (\d+)',l[-1])if l else None
 return a,b,rc,tuple(map(int,m.groups()))if m else None
t=time.monotonic();done=0;tot=[0]*11
with concurrent.futures.ThreadPoolExecutor(max_workers=workers)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in jobs]):
  a,b,rc,data=f.result()
  if rc==0 and data:
   done+=b-a
   for i,x in enumerate(data):tot[i]=max(tot[i],x)if i==8 else tot[i]+x
  print(a,b,rc,data,'types',done,'of',end-begin,'tot',tot,'wall',time.monotonic()-t,flush=True)
print('DONE types',done,'of',end-begin,'tot',tot,'wall',time.monotonic()-t,flush=True)
