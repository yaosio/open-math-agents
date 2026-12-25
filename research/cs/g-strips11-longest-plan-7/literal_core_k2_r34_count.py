"""Exact count only, shard actual topology file to avoid reparsing millions of lines."""
from pathlib import Path
import time,subprocess,concurrent.futures,re,sys
root=Path('literal-k2-r34-shards');root.mkdir(exist_ok=True)
with open('literal-core-k2-r34-n7.txt')as f:
 n,N=map(int,f.readline().split());jobs=[]
 for a in range(0,N,512):
  b=min(a+512,N);path=root/f'{a:06}-{b:06}.txt'
  with path.open('w')as o:
   o.write(f'{n} {b-a}\n')
   for _ in range(a,b):
    l=f.readline();m,g=map(int,l.split());o.write(l)
    for j in range(m+g):o.write(f.readline())
  jobs.append((a,b,path))
def run(j):
 a,b,path=j;log=Path(f'literal-core-k2-r34-count-{a:06}-{b:06}.log')
 with log.open('w')as f:z=subprocess.run(['timeout','90','./literal_surplus_search',str(path),'999','1','1'],stdout=f,stderr=subprocess.STDOUT)
 m=re.search(r'DONE topologies .* orientations (\d+)',log.read_text().splitlines()[-1]);return a,b,z.returncode,int(m[1])if m else 0
t=time.monotonic();cnt=0;done=0
with concurrent.futures.ThreadPoolExecutor(max_workers=int(sys.argv[1])if len(sys.argv)>1 else 1)as ex:
 for x in concurrent.futures.as_completed([ex.submit(run,j)for j in jobs]):
  a,b,rc,c=x.result()
  if rc==0:done+=b-a;cnt+=c
  print(a,b,'rc',rc,'count',c,'total',cnt,'types',done,'wall',time.monotonic()-t,flush=True)
print('DONE',done,'of',N,'orientation reps',cnt,'wall',time.monotonic()-t)
