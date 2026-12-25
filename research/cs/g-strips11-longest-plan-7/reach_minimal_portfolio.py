"""Bounded constructive signature-minimal pilots; cap is UNKNOWN."""
from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
import subprocess,time
jobs=[(f'saturated-guide-scc-rewire49-reachup-{i:03}.rules','guide-scc-rewire49.rules',200+i)for i in range(3,12)]
jobs += [('saturated-guide-lift-3-reachup-000.rules','guide-lift-3.rules',250),('saturated-guide-fw-4-reachup-000.rules','guide-fw-4.rules',251)]
def run(z):
 a,b,i=z;p=Path(f'reach-minimal-pilot-{i}.log')
 if not Path(b).exists():return i,'missing guide'
 with p.open('w')as o:r=subprocess.run(['timeout','90','./reach_signature_minimal',a,b,'60000','75',str(i),'2'],stdout=o,stderr=subprocess.STDOUT)
 return i,r.returncode,p.read_text().splitlines()[-1]
t=time.monotonic()
with ThreadPoolExecutor(max_workers=6)as ex:
 for x in as_completed([ex.submit(run,z)for z in jobs]):
  print(x.result(),'wall',time.monotonic()-t,flush=True)
