from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
import subprocess,time
jobs=[]
for i,l in enumerate(open('diversity-new-signatures.txt')):
 p=l.strip();guide=p.removeprefix('saturated-').split('-reachup-')[0]+'.rules';jobs.append((p,guide,701+i))
def run(x):
 p,g,i=x
 with open(f'diversity-reach-minimal-{i}.log','w')as o:r=subprocess.run(['timeout','60','./reach_signature_minimal',p,g,'60000','50',str(i),'2'],stdout=o,stderr=subprocess.STDOUT)
 return i,p,r.returncode,Path(f'diversity-reach-minimal-{i}.log').read_text().splitlines()[-1]
t=time.monotonic()
with ThreadPoolExecutor(max_workers=6)as ex:
 for f in as_completed([ex.submit(run,j)for j in jobs]):print(f.result(),'wall',time.monotonic()-t,flush=True)
