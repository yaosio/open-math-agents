import concurrent.futures,subprocess,time,re,glob
from pathlib import Path
counts={}
for f in glob.glob('literal-scc-profile-count-[0-9]*.log'):
 for l in Path(f).read_text().splitlines():
  m=re.match(r'PART (\d+) rawmatch \d+ canonicalmatch \d+ orientations (\d+)',l)
  if m:counts[int(m[1])]=int(m[2])
assert len(counts)==1034
jobs=[];a=0;k=0
for i in range(1034):
 if k and k+counts[i]>70_000_000:jobs.append((a,i,k));a=i;k=0
 k+=counts[i]
jobs.append((a,1034,k))
jobs.sort(key=lambda j:-j[2])
print('TOTAL',sum(counts.values()),'topologies',len(counts),'jobs',len(jobs),flush=True)
def run(j):
 a,b,k=j
 if Path('answer-prefix-beam.txt').exists():return j,'SKIP',0,0
 fn=f'literal-scc-profile-solve-{a:03}-{b:03}.log'
 with open(fn,'w')as f:r=subprocess.run(['timeout','180','./literal_scc_profile_search','literal-scc-profile-n7.txt','51','0','1',str(a),str(b)],stdout=f,stderr=subprocess.STDOUT)
 line=Path(fn).read_text().splitlines()[-1];m=re.search(r'DONE topologies .* evaluated (\d+) best (\d+)',line)
 return j,'EXACT' if r.returncode==0 and m and int(m[1])==k else 'UNKNOWN',int(m[1]) if m else 0,int(m[2]) if m else 0
s=time.monotonic();total=0;done=0;best=0
with concurrent.futures.ThreadPoolExecutor(max_workers=8)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in jobs]):
  j,st,n,d=f.result()
  if st=='EXACT':total+=n;done+=j[1]-j[0];best=max(best,d)
  print(j,st,n,d,'total',total,'topologies',done,'best',best,'wall',time.monotonic()-s,flush=True)
print('DONE total',total,'of',sum(counts.values()),'topologies',done,'/1034','best',best,'wall',time.monotonic()-s,flush=True)
