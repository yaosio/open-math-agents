import subprocess,concurrent.futures,time
from pathlib import Path
jobs=[(1,i,18592*i,18592*(i+1)) for i in range(12)] + [(2,i,14112*i,14112*(i+1)) for i in range(4)]
def run(j):
 mode,i,a,b=j;fn=f'sign-oneunbalanced-{mode}-{i:02}.log'
 with open(fn,'w') as f:
  r=subprocess.run(['timeout','420','./sign_profile_topology_oneunbalanced','paper-base.rules','0','1','51','0',str(a),str(b),'7',str(mode)],stdout=f,stderr=subprocess.STDOUT)
 t=Path(fn).read_text().splitlines()
 return j,r.returncode,t[-1] if t else ''
start=time.monotonic()
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
 fs=[ex.submit(run,j) for j in jobs]
 for f in concurrent.futures.as_completed(fs):
  j,rc,line=f.result();print(j,rc,line,'wall',time.monotonic()-start,flush=True)
print('DONE',time.monotonic()-start,flush=True)
