"""Bounded unique-graph enumeration, exact denominator and rank coverage."""
import subprocess,concurrent.futures,time,re
from pathlib import Path
started=time.monotonic();cap=1750;total=0;complete={}
prior={}
for l in Path('sign-any-paper-scheduler.log').read_text().splitlines():
 m=re.match(r'(\d+) EXACT \d+ (\d+) ',l)
 if m:prior[int(m[1])]=int(m[2])
counts={}
for i in range(1,76):
 p=Path(f'paper-global-row-topology-{i:03}.txt')
 counts[i]=int(p.open().readline().split()[1])
order=sorted(counts,key=lambda i:(-prior.get(i,0),counts[i]))
jobs=[]
for i in order:
 n=counts[i];chunks=(n+99_999_999)//100_000_000
 for k in range(chunks):jobs.append((i,k,n*k//chunks,n*(k+1)//chunks))
print('TOTAL',sum(counts.values()),'topologies',len(order),'jobs',len(jobs),'order',order,flush=True)
def run(j):
 i,k,a,b=j
 if time.monotonic()-started>=cap or Path('answer-prefix-beam.txt').exists():return j,'SKIP',0,0
 fn=f'sign-global-topo-{i:03}-{k:02}.log'
 rem=max(1,min(120,int(cap-(time.monotonic()-started))))
 with open(fn,'w') as f:r=subprocess.run(['timeout',str(rem),'./sign_global_rows',f'paper-global-row-topology-{i:03}.txt',str(a),str(b),'51'],stdout=f,stderr=subprocess.STDOUT)
 dat=Path(fn).read_text();m=re.search(r'DONE unique graphs (\d+) range \d+ \d+ best (\d+)',dat)
 return j,'EXACT' if r.returncode==0 and m and int(m[1])==b-a else 'UNKNOWN',int(m[1]) if m else 0,int(m[2]) if m else 0
best=0;covered=set()
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j) for j in jobs]):
  j,st,n,d=f.result();i,k,a,b=j
  if st=='EXACT':
   total+=n;best=max(best,d);complete[i]=complete.get(i,0)+n
   if complete[i]==counts[i]:covered.add(i)
  print(i,k,a,b,st,n,d,'total',total,'topologies',len(covered),'best',best,'wall',time.monotonic()-started,flush=True)
print('DONE coverage',total,'of',sum(counts.values()),'topologies',len(covered),'/ 75 best',best,'wall',time.monotonic()-started,flush=True)
