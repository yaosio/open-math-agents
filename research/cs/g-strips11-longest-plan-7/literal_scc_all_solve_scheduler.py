import concurrent.futures,subprocess,time,re,glob
from pathlib import Path
counts={}
for f in glob.glob('literal-scc-all-count-[0-9]*.log'):
 for l in Path(f).read_text().splitlines():
  m=re.match(r'PART (\d+) rawmatch \d+ canonicalmatch \d+ orientations (\d+)',l)
  if m:counts[int(m[1])]=int(m[2])
assert len(counts)==191070
a=1034;k=0;jobs=[]
for i in range(a,191070):
 if k and k+counts[i]>500_000_000:jobs.append((a,i,k));a=i;k=0
 k+=counts[i]
jobs.append((a,191070,k))
done=1034;total=sum(counts[i]for i in range(done));best=50;start=time.monotonic();cap=2400
print('TOTAL',sum(counts.values()),'topologies',len(counts),'prior exact',total,done,'jobs',len(jobs),flush=True)
def run(j):
 a,b,k=j
 if Path('answer-prefix-beam.txt').exists() or time.monotonic()-start>=cap:return j,'SKIP',0,0
 fn=f'literal-scc-all-solve-{a:06}-{b:06}.log'
 with open(fn,'w')as f:r=subprocess.run(['timeout',str(max(1,min(180,int(cap-(time.monotonic()-start))))),'./literal_scc_profile_search','literal-scc-all-n7.txt','51','0','1',str(a),str(b)],stdout=f,stderr=subprocess.STDOUT)
 line=Path(fn).read_text().splitlines()[-1];m=re.search(r'DONE topologies .* evaluated (\d+) best (\d+)',line)
 return j,'EXACT' if r.returncode==0 and m and int(m[1])==k else 'UNKNOWN',int(m[1])if m else 0,int(m[2])if m else 0
with concurrent.futures.ThreadPoolExecutor(max_workers=8)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in jobs]):
  j,st,n,d=f.result()
  if st=='EXACT':total+=n;done+=j[1]-j[0];best=max(best,d)
  print(j,st,n,d,'total',total,'topologies',done,'best',best,'wall',time.monotonic()-start,flush=True)
print('DONE total',total,'of',sum(counts.values()),'topologies',done,'/191070 best',best,'wall',time.monotonic()-start,flush=True)
