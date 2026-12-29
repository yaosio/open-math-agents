"""Exact final literal repair for bulk capacity survivors."""
from full_fiber_repair import *
from cnf_counter import CNF
from pathlib import Path
from binary_count import binsum,exact,le
import subprocess
def build(A,blocks,grp,mask,k):
 ids=[i for i,b in enumerate(blocks) if b&~mask==0];C=CNF(0);X={i:C.var() for i in ids};C.exact_groups([[v] for v in X.values()],3*k+1);P=F[ids];D=np.count_nonzero(P[:,None]!=P[None,:],axis=2)
 for i,j in np.argwhere(np.triu(D<3,1)):C.add(-X[ids[i]],-X[ids[j]])
 groups={}
 for i in ids:groups.setdefault(int(TAIL[i]),[]).append(X[i])
 Z=[C.count(q,3) for q in groups.values() if len(q)>=3];C.atmost(Z,k-4)
 return C,X,ids
if __name__=='__main__':
 k=int(sys.argv[1]);cad,trim=sys.argv[2:4];results=[]
 for name,cc,A,blocks,grp in prepare():
  f0=Path(f'/tmp/a373-fiber-seed-{name}.k{k}.survive')
  if not f0.exists():continue
  for j,l in enumerate(f0.read_text().splitlines()):
   mask,cap=map(int,l.split());C,X,ids=build(A,blocks,grp,mask,k);f=Path(f'/tmp/a373-fiber-repair{k}-{name}-{j}.cnf');C.dump(f);p=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify');t=time.monotonic()
   with o.open('w') as a:rc=subprocess.run([cad,'-q','-t','5',str(f),str(p)],stdout=a).returncode
   if rc==20:
    with v.open('w') as a:subprocess.run([trim,str(f),str(p)],stdout=a,stderr=subprocess.STDOUT)
    assert 's VERIFIED' in v.read_text()
   if rc==10:
    S={int(x) for l in o.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0};W=np.array([w for w,g in zip(A,grp) if not mask>>int(g)&1]+[F[i] for i,x in X.items() if x in S]);assert len(W)==100 and np.all(np.count_nonzero(W[:,None]!=W[None,:],axis=2)[np.triu_indices(100,1)]>=3)
    Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True);sys.exit(0)
   results.append(dict(seed=name,k=k,mask=mask,cap=cap,rc=rc,verified=rc==20,sec=time.monotonic()-t,vars=C.n,clauses=len(C.C)));print(name,j,rc,len(ids),round(results[-1]['sec'],3),flush=True);json.dump(results,open(f'/tmp/a373-full-fiber-repair{k}-manifest.json','w'))
 print('total',len(results),'verified',sum(r['verified'] for r in results),flush=True)
