"""Same 6/3/5 SCC-size/edge-count family with exactly one complement pair
within either smaller SCC (3 or 5), all other pairs cross-SCC."""
from pathlib import Path
import concurrent.futures,subprocess,time,re,sys
root=Path('literal-scc-onewithin-shards');root.mkdir(exist_ok=True)
with open('literal-scc-all-n7.txt')as f:
 n,N=map(int,f.readline().split());jobs=[]
 for a in range(0,N,1024):
  b=min(N,a+1024);p=root/f'{a:06}-{b:06}.txt';jobs.append((a,b,p))
  with p.open('w')as o:
   o.write(f'{n} {b-a}\n')
   for _ in range(a,b):
    l=f.readline();m,g=map(int,l.split());o.write(l)
    for j in range(m+g):o.write(f.readline())
def run(j):
 a,b,p=j;log=Path(f'literal-scc-onewithin-count-{a:06}-{b:06}.log')
 with log.open('w')as f:r=subprocess.run(['timeout','120','./literal_scc_onewithin',str(p),'999','1','1'],stdout=f,stderr=subprocess.STDOUT)
 m=re.search(r'DONE topologies .* orientations (\d+)',log.read_text().splitlines()[-1]);return j,r.returncode,int(m[1])if m else 0
t=time.monotonic();total=done=0
with concurrent.futures.ThreadPoolExecutor(max_workers=2)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in jobs]):
  j,rc,c=f.result()
  if rc==0:total+=c;done+=j[1]-j[0]
  print(j[0],j[1],rc,c,'total',total,'types',done,'wall',time.monotonic()-t,flush=True)
print('DONE total',total,'types',done,'of',N,'wall',time.monotonic()-t)
