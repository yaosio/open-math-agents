"""Exact FULL-code branch: a degree16 root with 12 mixed triangles,
normalize excess C6 or C3+C3 and high-coordinate signs. No fixed
seven-neighbor star canonicalization (would conflict with this one).
"""
from itertools import product,combinations
from pathlib import Path
import numpy as np,subprocess,sys
from cnf_counter import CNF
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);wt=np.count_nonzero(F,axis=1);S=np.r_[0,np.flatnonzero(wt>=3)]
X={int(x):i+1 for i,x in enumerate(S)};C=CNF(len(S));C.add(X[0]);G=[]
for p in product(range(3),repeat=4):
 q=[X[int(x)] for x in S[np.all(F[S,:4]==p,axis=1)]];C.atmost(q,3)
 if q:G.append([C.count(q,k) for k in range(1,min(3,len(q))+1)])
C.exact_groups(G,100)
for i,a in enumerate(S):
 for b in S[:i][np.count_nonzero(F[S[:i]]!=F[a],axis=1)<3]:C.add(-X[int(a)],-X[int(b)])
T=np.flatnonzero(wt==3);C.exact_groups([[X[int(x)]] for x in T],16)
base=list(C.C);bn=C.n
cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';trim='/tmp/drat-trim/drat-trim'
for name,cycles in [('C6',[(0,1,2,3,4,5)]),('2C3',[(0,1,2),(3,4,5)])]:
 C.C=list(base);C.n=bn;C.Y={}
 E={tuple(sorted((v[i],v[(i+1)%len(v)]))) for v in cycles for i in range(len(v))}
 for i,j in combinations(range(7),2):
  cell={(a,b):[X[int(x)] for x in T[(F[T,i]==a)&(F[T,j]==b)]] for a,b in product((1,2),repeat=2)}
  for q in cell.values():C.atmost(q,1)
  if (i,j) in E:
   for ab,q in cell.items():
    if ab==(2,2):C.atmost(q,0)
    else:C.add(*q)
  else:
   z=C.var()
   for ab,q in cell.items():
    active=z if ab[0]==ab[1] else -z;C.add(-active,*q)
    for x in q:C.add(-x,active)
 fn='/tmp/a373-low-shell-full-'+name+'.cnf';C.dump(fn);print(name,'vars',C.n,'clauses',len(C.C),flush=True)
 r=subprocess.run([cad,'-t',sys.argv[1],fn,fn+'.drat'],capture_output=True,text=True);Path(fn+'.out').write_text(r.stdout+r.stderr)
 if r.returncode==10:
  model={int(x) for l in r.stdout.splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0}
  W=[tuple(F[x]) for x in S if X[int(x)] in model];assert len(W)==len(set(W))==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(W,2))
  Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',name,flush=True);break
 elif r.returncode==20:
  try:
   v=subprocess.run([trim,fn,fn+'.drat'],capture_output=True,text=True,timeout=60);print(name,'UNSAT','VERIFIED' in v.stdout,flush=True)
  except subprocess.TimeoutExpired:print(name,'UNSAT verification cap',flush=True)
 else:print(name,'UNKNOWN',r.returncode,flush=True)
