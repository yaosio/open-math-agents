import concurrent.futures,subprocess,time,re
from pathlib import Path
jobs=[(i,min(i+32,1034))for i in range(0,1034,32)]
def run(j):
 a,b=j;fn=f'literal-scc-profile-count-{a:03}-{b:03}.log'
 with open(fn,'w') as f:r=subprocess.run(['timeout','180','./literal_scc_profile_search','literal-scc-profile-n7.txt','999','1','1',str(a),str(b)],stdout=f,stderr=subprocess.STDOUT)
 return j,r.returncode,Path(fn).read_text().splitlines()[-1]
s=time.monotonic();total=0;done=0
with concurrent.futures.ThreadPoolExecutor(max_workers=8)as ex:
 for f in concurrent.futures.as_completed([ex.submit(run,j)for j in jobs]):
  j,rc,line=f.result();m=re.search(r'DONE topologies .* orientations (\d+)',line)
  if rc==0 and m:total+=int(m[1]);done+=j[1]-j[0]
  print(j,rc,line,'total orientations',total,'topologies',done,'wall',time.monotonic()-s,flush=True)
print('DONE total',total,'topologies',done,'wall',time.monotonic()-s,flush=True)
