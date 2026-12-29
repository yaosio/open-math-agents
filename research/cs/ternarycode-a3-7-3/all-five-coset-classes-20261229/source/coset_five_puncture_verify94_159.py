"""Independent exact SAT 12-word refutations for two 45-word 5D pools."""
from itertools import product,combinations
from pathlib import Path
from cnf_counter import CNF
from coset_five_normalization import P,base
import subprocess,json,time
J=json.load(open('/tmp/a373-coset-five-normalization.json'))
F=list(product(range(3),repeat=5));ret=[0,1,2,3,5]
for i in (94,159):
 r=J[i];T=base+[tuple(r['type'])];H=[P[r['s'][j]] for j in ret]
 def syn(w):return tuple(sum(a*b[k] for a,b in zip(w,H))%3 for k in range(3))
 assert len(set(map(syn,F)))==27
 V=[w for w in F if syn(w) in T];assert len(V)==45
 C=CNF(0);X={w:C.var() for w in V};C.exact_groups([[a] for a in X.values()],12)
 for a,b in combinations(V,2):
  if sum(x!=y for x,y in zip(a,b))<3:C.add(-X[a],-X[b])
 f=Path(f'/tmp/a373-coset-five-puncture-verify-{i}.cnf');C.dump(f);pr=f.with_suffix('.drat');o=f.with_suffix('.out');t=time.monotonic()
 with o.open('w') as z:rc=subprocess.run(['/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical','-q','-t','10',str(f),str(pr)],stdout=z).returncode
 assert rc==20
 q=subprocess.run(['/tmp/drat-trim/drat-trim',str(f),str(pr)],capture_output=True,text=True);assert 's VERIFIED' in q.stdout
 print(i,'45 words, upper11, exact DRAT verified',time.monotonic()-t,flush=True)
