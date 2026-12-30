"""Reuse audited deletion-minimal defect repair for NEW nonisometric
near100 seeds, exact increasing distance from seed. If outside word
compatible with all seed words exists, deleting a conflict endpoint
gives actual100 immediately. Otherwise smallest repair removes at
least one conflict endpoint, every added word conflicts with >=1
removed seed word, every non-conflict removed seed word conflicts
with >=2 added words (else swapping it back shortens repair).
Incremental radius certificates only for tested seed(s).
"""
import sys,json,time,subprocess,hashlib
from pathlib import Path
from itertools import combinations
from new_anchor_defect_model import model,F
from mixed_projection_extension import run
A=json.load(open(sys.argv[1]))['X'];seeds=[]
for line in open(sys.argv[2]):
 n,*v=map(int,line.split());assert n==len(v);P=set(x for x in v if x>0);W=[i for i,x in enumerate(A) if x in P];assert len(W)==100;seeds.append(W)
cad=sys.argv[3];trim=sys.argv[4];cap=int(sys.argv[5]);maxr=int(sys.argv[6]);out=[];path=Path('/tmp/a373-new-anchor-defect-results.json')
for k,W in enumerate(seeds[:int(sys.argv[7])]):
 S=set(W);bad=[(x,y) for x,y in combinations(W,2) if sum(a!=b for a,b in zip(F[x],F[y]))<3];assert bad
 zero=[i for i in range(2187) if i not in S and all(sum(a!=b for a,b in zip(F[i],F[x]))>=3 for x in W)]
 if zero:
  # these current seeds have exactly one conflict pair
  assert len(bad)==1
  Q=list(S-{bad[0][0]})+[zero[0]];assert len(Q)==100 and all(sum(a!=b for a,b in zip(F[x],F[y]))>=3 for x,y in combinations(Q,2));Path('/tmp/a373-new-anchor-defect-answer.txt').write_text('\n'.join(''.join(map(str,F[x])) for x in Q)+'\n');print('ACTUAL SAT solution via zero conflicts');sys.exit(0)
 for r in range(1,maxr+1):
  t=time.monotonic();C,X,Y,n,h,rounds,conf=model(W,r);base=Path(f'/tmp/a373-new-anchor-defect-{k}-{r}.cnf');C.dump(base);rc,ok,sec,o=run(base,cad,trim,cap)
  row=dict(seed=k,budget=r,eligible=n,kernel=h,rounds=rounds,status=rc,verified=ok,solve_sec=sec,total_sec=time.monotonic()-t,cnf_sha256=hashlib.sha256(base.read_bytes()).hexdigest())
  pf=base.with_suffix('.drat')
  if pf.exists():row['proof_sha256']=hashlib.sha256(pf.read_bytes()).hexdigest()
  out.append(row);path.write_text(json.dumps(out));print(row,flush=True)
  if rc==10:
   P={int(x) for l in o.read_text().splitlines() if l.startswith('v ') for x in l[2:].split() if x!='0'};R=[w for j,w in enumerate(W) if X[j] not in P]+[x for x,y in Y.items() if y in P]
   assert len(R)==100 and len(set(R))==100 and all(sum(a!=b for a,b in zip(F[x],F[y]))>=3 for x,y in combinations(R,2));Path('/tmp/a373-new-anchor-defect-answer.txt').write_text('\n'.join(''.join(map(str,F[x])) for x in R)+'\n');print('ACTUAL SAT VERIFIED',flush=True);sys.exit(0)
  # Current radius result not independently verified: do not use
  # deletion-minimal property at a higher radius without lower proof.
  if rc!=20 or not ok:break
  # Disk quota: retain compact proofs only, remove reproducible CNF after recording digest.
  import gzip
  if pf.exists() and pf.stat().st_size<3_000_000:
   pf.with_suffix('.drat.gz').write_bytes(gzip.compress(pf.read_bytes(),mtime=0))
  if pf.exists():pf.unlink()
  base.unlink()
print('END checked',len(out),flush=True)
