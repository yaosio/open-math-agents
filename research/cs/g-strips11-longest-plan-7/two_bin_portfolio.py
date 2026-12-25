from pathlib import Path
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor,as_completed
import json,subprocess,time,sys
R=json.loads(Path('two-bin-6cross-1loop-pair-orbits.json').read_text())
A=defaultdict(list)
for s,t,m in R:A[s].append(t)
root=Path('two-bin-6cross-exact');root.mkdir(exist_ok=True)
def norm(file,s):return ''.join(f'{p^(s>>(p//2)&1)} {e^(s>>(e//2)&1)}\n'for p,e in [tuple(map(int,l.split()))for l in open(file)])
cap=int(sys.argv[1])if len(sys.argv)>1 else 1000000
def run(z):
 s,T=z
 b=root/f'{s}.rules';g=root/f'{s}-guide.rules';p=root/f'{s}.goals';log=root/f'{s}.log'
 b.write_text(norm('two-bin-6cross-1loop.rules',s));g.write_text(norm('guide-two-bin-6cross-1loop.rules',s));p.write_text(''.join(f'{s^t}\n'for t in T))
 with log.open('w')as o:r=subprocess.run(['timeout','240','./edge_delete_incidence_theorems','7','51',str(b),'-1',str(cap),'1','',str(g),str(p)],stdout=o,stderr=subprocess.STDOUT)
 ls=log.read_text().splitlines();return s,len(T),r.returncode,sum(l.startswith('EXACT GOAL')for l in ls),ls[-1]if ls else ''
t=time.monotonic();total=0
with ThreadPoolExecutor(max_workers=7)as ex:
 for f in as_completed([ex.submit(run,x)for x in A.items()]):
  x=f.result();total+=x[3];print(x,'total exact',total,'of',len(R),'wall',time.monotonic()-t,flush=True)
print('DONE exact',total,'of',len(R),'seconds',time.monotonic()-t,flush=True)
