"""Independent reconstruction of two 34-infeasible slices (different
sphere-packing encoding, no local slice caps and no lex or root constraints)."""
from itertools import product,combinations
from pathlib import Path
import subprocess,time
from cnf_counter import CNF
from coset_five_normalization import P,base
import json
J=json.load(open('/tmp/a373-coset-five-normalization.json'))
F=list(product(range(3),repeat=6))
def ball(w):
 yield w
 for j in range(6):
  for a in range(3):
   if a!=w[j]:yield w[:j]+(a,)+w[j+1:]
for i,j in [(38,4),(138,3),(146,0)]:
 r=J[i];T=base+[tuple(r['type'])];H=[P[k] for k in r['s']];del H[j]
 def syn(w):return tuple(sum(a*b[k] for a,b in zip(w,H))%3 for k in range(3))
 assert len(set(map(syn,F)))==27
 V=[w for w in F if syn(w) in T];assert len(V)==135
 C=CNF(0);X={w:C.var() for w in V};C.exact_groups([[a] for a in X.values()],34)
 spheres={}
 for w in V:
  for u in ball(w):spheres.setdefault(u,[]).append(X[w])
 for q in spheres.values():
  for a,b in combinations(q,2):C.add(-a,-b)
 f=Path(f'/tmp/a373-coset-five-general-slice-independent-{i}-{j}.cnf');C.dump(f);pr=f.with_suffix('.drat');o=f.with_suffix('.out');t=time.monotonic()
 with o.open('w') as z:rc=subprocess.run(['/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical','-q','-t','20',str(f),str(pr)],stdout=z).returncode
 ok=False
 if rc==20:
  q=subprocess.run(['/tmp/drat-trim/drat-trim',str(f),str(pr)],capture_output=True,text=True);ok='s VERIFIED' in q.stdout;assert ok
 print(i,j,'vars',C.n,'clauses',len(C.C),'rc',rc,'verified',ok,'sec',time.monotonic()-t,flush=True)
