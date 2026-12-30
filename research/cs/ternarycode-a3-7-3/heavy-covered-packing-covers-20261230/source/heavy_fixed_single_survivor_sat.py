"""Exact U extension of a fixed heavy+covered assignment, no assumptions beyond allowed pools.
An UNSAT result needs separate DRAT replay. A SAT result needs original placement reconstruction.
"""
from itertools import product,combinations
from pathlib import Path
from cnf_counter import CNF
import sys,subprocess
P=list(product(range(3),repeat=3));V=list(product(range(3),repeat=4));H=(0,4,8);hd=lambda a,b:sum(x!=y for x,y in zip(a,b));U=[p for p in P if all(hd(p,P[h])>=2 for h in H)]
for l in Path(sys.argv[1]).read_text().splitlines():
 if not l.startswith('SURV '):continue
 s=l.split();leaf=int(s[1]);
 if leaf!=int(sys.argv[2]):continue
 pool=[(int(a)<<64)|int(b) for a,b in (x.split(':') for x in s[5:17])];assert len(pool)==12 and s[17]=='caps';caps=list(map(int,s[18:30]));assert s[30]=='edges';ec=list(map(int,s[31:]));edges=[(i,j) for i,j in combinations(range(12),2) if hd(U[i],U[j])==1];assert len(ec)==len(edges)
 C=CNF(0);X={p+v:C.var() for p,q in zip(U,pool) for i,v in enumerate(V) if q>>i&1};slots=[[x for w,x in X.items() if w[:3]==p] for p in U]
 us=[]
 for i,a in enumerate(slots):
  C.atmost(a,caps[i]);us.append([C.count(a,j) for j in range(1,caps[i]+1)])
 C.exact_groups(us,56)
 for (i,j),k in zip(edges,ec):C.atmost(us[i]+us[j],k)
 for (a,i),(b,j) in combinations(X.items(),2):
  if hd(a,b)<3:C.add(-i,-j)
 path=Path(f'/tmp/a373-heavy-fixed-survivor-{leaf}.cnf');C.dump(path);print('leaf',leaf,'vars',C.n,'clauses',len(C.C),'words',len(X),flush=True)
 proof=path.with_suffix('.drat');p=subprocess.run(['/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical','-t','180',str(path),str(proof)],capture_output=True,text=True);print('rc',p.returncode,flush=True);Path(str(path)+'.satlog').write_text(p.stdout+p.stderr)
 if p.returncode==10:
  vs=set(int(x) for l in p.stdout.splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0);words=[''.join(map(str,w)) for w,x in X.items() if x in vs];assert len(words)==56 and all(hd(a,b)>=3 for a,b in combinations(words,2));Path('/tmp/a373-heavy-fixed-survivor-U-witness.txt').write_text('\n'.join(words)+'\n')
 elif p.returncode==20:
  q=subprocess.run(['/tmp/drat-trim/drat-trim',str(path),str(proof)],capture_output=True,text=True);print('DRAT',q.returncode,q.stdout[-500:],flush=True)
 break
