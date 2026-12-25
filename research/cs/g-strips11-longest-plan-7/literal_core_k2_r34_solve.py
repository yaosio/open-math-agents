"""Exact threshold-51 enumeration of all remaining 16-action positive-in/out
literal skeleton types, with per-graph two-ended center coverage."""
import concurrent.futures,subprocess,time,re,glob
from pathlib import Path
jobs=[]
for path in sorted(Path('literal-k2-r34-shards').glob('*.txt')):
 tag=path.stem;a,b=map(int,tag.split('-'))
 count=[]
 for line in Path(f'literal-core-k2-r34-count-{tag}.log').read_text().splitlines():
  m=re.match(r'PART (\d+) rawmatch \d+ canonicalmatch \d+ orientations (\d+)',line)
  if m:count.append(int(m[2]))
 assert len(count)==b-a
 u=0;t=0
 for i,c in enumerate(count):
  if t and t+c>900_000_000:
   jobs.append((path,u,i,t,a+u,a+i));u=i;t=0
  t+=c
 jobs.append((path,u,len(count),t,a+u,b))
print('TOTAL',len(jobs),'jobs',sum(j[3]for j in jobs),'representatives',flush=True)
assert sum(j[3]for j in jobs)==774467242496
# Exact completion log enables restart without redoing completed rank intervals.
completed=set()
for f in Path('.').glob('literal-core-k2-r34-solve-*.log'):
 if f.name.endswith('scheduler.log'):continue
 m=re.search(r'solve-(\d+)-(\d+)\.log',f.name)
 if not m:continue
 q=re.search(r'DONE topologies .* evaluated (\d+) observed best (\d+) centers (\d+) skips (\d+)',f.read_text().splitlines()[-1] if f.stat().st_size else '')
 if q:completed.add((int(m[1]),int(m[2]),int(q[1])))
def run(j):
 path,u,v,k,a,b=j
 if any(Path('.').glob('answer*txt')):return j,'SKIP',0,0,0,0
 fn=f'literal-core-k2-r34-solve-{a:06}-{b:06}.log'
 if (a,b,k)in completed:
  m=re.search(r'DONE topologies .* evaluated (\d+) observed best (\d+) centers (\d+) skips (\d+)',Path(fn).read_text().splitlines()[-1]);return j,'EXACT',int(m[1]),int(m[2]),int(m[3]),int(m[4])
 with open(fn,'w')as f:r=subprocess.run(['timeout','240','./literal_surplus_centers2',str(path),'51','0','1',str(u),str(v)],stdout=f,stderr=subprocess.STDOUT)
 m=re.search(r'DONE topologies .* evaluated (\d+) observed best (\d+) centers (\d+) skips (\d+)',Path(fn).read_text().splitlines()[-1] if Path(fn).stat().st_size else '')
 if r.returncode==0 and m and int(m[1])==k:return j,'EXACT',int(m[1]),int(m[2]),int(m[3]),int(m[4])
 return j,'UNKNOWN',0,0,0,0
s=time.monotonic();total=done=best=centers=skips=0
with concurrent.futures.ThreadPoolExecutor(max_workers=8)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in jobs]):
  j,st,n,d,c,k=f.result()
  if st=='EXACT':total+=n;done+=j[5]-j[4];best=max(best,d);centers+=c;skips+=k
  print(j[4],j[5],st,n,'observed best',d,'centers',c,'skips',k,'total',total,'types',done,'max observed',best,'wall',time.monotonic()-s,flush=True)
print('DONE total',total,'of',sum(j[3]for j in jobs),'types',done,'of',79944,'centers',centers,'skips',skips,'max observed',best,'wall',time.monotonic()-s,flush=True)
