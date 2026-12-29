"""Classify all line-free 3D slices from the independent orbit enumerator.
Each possible lift is a no-triple length-five d>=3 code. SAT witnesses checked
directly; every negative has a replayed DRAT proof."""
from fixed_projected_notriple import build
from itertools import product,combinations
from pathlib import Path
import json,subprocess,sys,time
from collections import Counter
F=list(product(range(3),repeat=3))
cad,trim=sys.argv[1:3];start=time.monotonic()
rows=[tuple(map(int,x.split())) for x in open('/tmp/a373-projected-dense3-minimal.tsv')]
counts=Counter();out=[]
for it,(k,m) in enumerate(sorted(rows,reverse=True)):
 W=[F[i] for i in range(27) if m>>i&1];assert len(W)==k
 C,Y=build(W);f=Path('/tmp/a373-dense3-minimal-case.cnf');C.dump(f);p=f.with_suffix('.drat')
 rc=subprocess.run([cad,'-q','-t','3',str(f),str(p)],capture_output=True,text=True)
 if rc.returncode==20:
  r=subprocess.run([trim,str(f),str(p)],capture_output=True,text=True);assert 's VERIFIED' in r.stdout
  counts[k,'UNSAT']+=1;out.append((k,m,20))
 elif rc.returncode==10:
  M={int(z) for l in rc.stdout.splitlines() if l.startswith('v ') for z in l.split()[1:] if int(z)>0}
  V=[tuple(next(t for t,v in enumerate(y) if v in M) for y in yy)+w for w,yy in zip(W,Y)]
  assert all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(V,2))
  S=set(V)
  assert all(tuple(a if a==b else 3-a-b for a,b in zip(x,y)) not in S for x,y in combinations(V,2) if sum(a!=b for a,b in zip(x,y))==3)
  counts[k,'SAT']+=1;out.append((k,m,10,V))
 else:counts[k,'CAP']+=1;out.append((k,m,0))
 if it%100==0:print(it,k,dict(counts),time.monotonic()-start,flush=True)
 json.dump(out,open('/tmp/a373-projected-dense3-minimal-results.json','w'))
for k in range(12,19):print('SIZE',k,dict((x,counts[k,x]) for x in ['SAT','UNSAT','CAP']),flush=True)
print('seconds',time.monotonic()-start,flush=True)
