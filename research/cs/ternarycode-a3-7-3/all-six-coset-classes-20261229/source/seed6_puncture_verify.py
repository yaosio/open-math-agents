"""Independent exact 12-code refutations for all four six-coset
supports of the known 99 seed, via 9 isometric five-coordinate slices."""
from itertools import product,combinations
from pathlib import Path
from cnf_counter import CNF
import subprocess,json,time
J=json.load(open('/tmp/a373-seed6-puncture-caps.json'));F=list(product(range(3),repeat=5))
for i in range(4):
 r=next(r for r in J if r['i']==i and len(r['coords'])==5 and r['total']==99)
 H=list(zip(*[tuple(map(int,w)) for w in r['H']]));G=[H[j] for j in r['coords']];T={tuple(w) for w in r['T']}
 def syn(w):return tuple(sum(a*b[k] for a,b in zip(w,G))%3 for k in range(3))
 assert len(set(map(syn,F)))==27
 V=[w for w in F if syn(w) in T];assert len(V)==54
 C=CNF(0);X={w:C.var() for w in V};C.exact_groups([[a] for a in X.values()],12)
 for a,b in combinations(V,2):
  if sum(x!=y for x,y in zip(a,b))<3:C.add(-X[a],-X[b])
 f=Path(f'/tmp/a373-seed6-puncture-verify-{i}.cnf');C.dump(f);pr=f.with_suffix('.drat');o=f.with_suffix('.out');t=time.monotonic()
 with o.open('w') as z:rc=subprocess.run(['/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical','-q','-t','10',str(f),str(pr)],stdout=z).returncode
 assert rc==20
 q=subprocess.run(['/tmp/drat-trim/drat-trim',str(f),str(pr)],capture_output=True,text=True);assert 's VERIFIED' in q.stdout
 print(i,r['coords'],'pool54 upper11 DRAT verified',time.monotonic()-t,flush=True)
