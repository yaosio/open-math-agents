"""Independent exact SAT replay of all five-coordinate slice exclusions in
the specific seed column family; no symmetry breaking or extra caps."""
from itertools import product,combinations
from pathlib import Path
from cnf_counter import CNF
import json,subprocess,time
H=list(zip(*[tuple(map(int,w)) for w in ['1010212','0110001','0001110']]));F=list(product(range(3),repeat=5))
R=json.load(open('/tmp/a373-seed6-all-slice-caps.json'));out=[];st=time.monotonic()
for r in R:
 if not r['excluded']:continue
 assert r['proof']['k']==5 and len(r['coords'])==5;G=[H[j] for j in r['coords']];T={tuple(w) for w in r['T']}
 def syn(w):return tuple(sum(a*b[k] for a,b in zip(w,G))%3 for k in range(3))
 assert len(set(map(syn,F)))==27
 V=[w for w in F if syn(w) in T];assert len(V)==54
 k=r['proof']['cap']+1;C=CNF(0);X={w:C.var() for w in V};C.exact_groups([[a] for a in X.values()],k)
 for a,b in combinations(V,2):
  if sum(x!=y for x,y in zip(a,b))<3:C.add(-X[a],-X[b])
 f=Path(f'/tmp/a373-seed6-all-slice-verify-{r["mask"]}.cnf');C.dump(f);p=f.with_suffix('.drat');o=f.with_suffix('.out');t=time.monotonic()
 with o.open('w') as z:rc=subprocess.run(['/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical','-q','-t','5',str(f),str(p)],stdout=z).returncode
 if rc!=20:print('UNVERIFIED',r['mask'],rc,flush=True);continue
 q=subprocess.run(['/tmp/drat-trim/drat-trim',str(f),str(p)],capture_output=True,text=True);assert 's VERIFIED' in q.stdout
 out.append(dict(mask=r['mask'],coords=r['coords'],cap=k-1,verified=True,sec=time.monotonic()-t))
 print(r['mask'],'cap',k-1,'verified',time.monotonic()-t,flush=True);json.dump(out,open('/tmp/a373-seed6-all-slice-verify.json','w'))
print('verified',len(out),'total seconds',time.monotonic()-st)
