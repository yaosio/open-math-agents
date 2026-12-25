"""Exact threshold search of 17-action balanced literal skeletons with at
most two exceptional vertices, after 16-action portfolio exits."""
from pathlib import Path
import concurrent.futures,subprocess,re,time
src=[('literal-core-k3-r1-n7.txt','literal-core-k3-r1-count.log'),('literal-core-k3-r2-n7.txt','literal-core-k3-r2-count.log')]
root=Path('literal-k3-r12-shards');root.mkdir(exist_ok=True)
jobs=[];offset=0
for name,log in src:
 count=[]
 for l in Path(log).read_text().splitlines():
  m=re.match(r'PART (\d+) rawmatch \d+ canonicalmatch \d+ orientations (\d+)',l)
  if m:count.append(int(m[2]))
 with open(name)as f:
  n,N=map(int,f.readline().split());assert len(count)==N
  for a in range(0,N,256):
   b=min(N,a+256);path=root/f'{offset+a:06}-{offset+b:06}.txt'
   with open(path,'w')as o:
    o.write(f'{n} {b-a}\n')
    for _ in range(a,b):
     l=f.readline();m,g=map(int,l.split());o.write(l)
     for j in range(m+g):o.write(f.readline())
   u=a;t=0
   for i in range(a,b):
    c=count[i]
    if t and t+c>800_000_000:jobs.append((path,u-a,i-a,t,offset+u,offset+i));u=i;t=0
    t+=c
   jobs.append((path,u-a,b-a,t,offset+u,offset+b))
 offset+=N
totalcount=sum(j[3]for j in jobs);assert totalcount==78376619648,(totalcount,offset)
print('TOTAL',totalcount,'topologies',offset,'jobs',len(jobs),flush=True)
completed=set()
for f in Path('.').glob('literal-core-k3-r12-solve-*.log'):
 if f.name.endswith('scheduler.log')or not f.stat().st_size:continue
 m=re.search(r'solve-(\d+)-(\d+)\.log',f.name)
 q=re.search(r'DONE topologies .* evaluated (\d+) observed best (\d+) centers (\d+) skips (\d+)',f.read_text().splitlines()[-1])
 if m and q:completed.add((int(m[1]),int(m[2]),int(q[1])))
def run(j):
 path,u,v,k,a,b=j
 if any(Path('.').glob('answer*txt')):return j,'SKIP',0,0,0,0
 fn=f'literal-core-k3-r12-solve-{a:06}-{b:06}.log'
 if (a,b,k)not in completed:
  with open(fn,'w')as f:r=subprocess.run(['timeout','180','./literal_surplus_centers2',str(path),'51','0','1',str(u),str(v)],stdout=f,stderr=subprocess.STDOUT)
  if r.returncode:return j,'UNKNOWN',0,0,0,0
 m=re.search(r'DONE topologies .* evaluated (\d+) observed best (\d+) centers (\d+) skips (\d+)',Path(fn).read_text().splitlines()[-1] if Path(fn).stat().st_size else '')
 return (j,'EXACT',int(m[1]),int(m[2]),int(m[3]),int(m[4]))if m and int(m[1])==k else(j,'UNKNOWN',0,0,0,0)
start=time.monotonic();total=done=best=centers=skips=0
with concurrent.futures.ThreadPoolExecutor(max_workers=8)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in jobs]):
  j,st,n,d,c,k=f.result()
  if st=='EXACT':total+=n;done+=j[5]-j[4];best=max(best,d);centers+=c;skips+=k
  print(j[4],j[5],st,n,'best observed',d,'centers',c,'skips',k,'total',total,'types',done,'wall',time.monotonic()-start,flush=True)
print('DONE',total,'of',totalcount,'types',done,'of',offset,'max observed',best,'centers',centers,'skips',skips,'seconds',time.monotonic()-start)
