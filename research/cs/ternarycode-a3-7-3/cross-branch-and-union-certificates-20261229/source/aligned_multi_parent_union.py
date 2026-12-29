"""Exact union selection from several aligned valid99 parents.
Greedy/LP stages only prune via exact checked fractional clique cover.
SAT result checked literally; proof caps not exclusion."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict
import numpy as np,json,time,subprocess
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from cnf_counter import CNF
P=[list(map(int,l.split())) for l in open('/tmp/a373-alignment-batch-parents.txt').read().splitlines()[1:]]
G=defaultdict(set)
for l in open('/tmp/a373-alignment-batch-pairs.txt'):
 i,j=map(int,l.split());G[i].add(j);G[j].add(i)
F=np.array(list(product(range(3),repeat=7)),dtype=np.int8);D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
rows=[np.flatnonzero(D[i]<=1) for i in range(len(F))]
for K in combinations(range(7),5):
 z=F[:,K]@np.array([81,27,9,3,1]);rows.extend(np.flatnonzero(z==i) for i in range(243))
r=np.repeat(np.arange(len(rows)),[len(q) for q in rows]);c=np.concatenate(rows)
A=coo_matrix((np.ones(len(r)),(r,c)),shape=(len(rows),len(F))).tocsr()
U={}
for i,v in G.items():
 if len(v)<2:continue
 q=tuple(sorted(set(P[i]).union(*(set(P[j]) for j in v))))
 U[q]=[i]+sorted(v)
print('unique multi-parent unions',len(U),flush=True)
R=[];root=Path('../scratch-cache');cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';trim='/tmp/drat-trim/drat-trim';t0=time.monotonic()
for k,(q,parents) in enumerate(sorted(U.items(),key=lambda item:len(item[0]))):
 n=len(q);M=A[:,q];non=np.flatnonzero(np.asarray(M.getnnz(axis=1))>1)
 # Include singleton rows for vertices that have no nonsingleton row.
 covered=np.asarray(M[non,:].getnnz(axis=0)).ravel()>0
 if not np.all(covered):non=np.flatnonzero(np.asarray(M.getnnz(axis=1))>0)
 M=M[non,:];res=linprog(-np.ones(n),A_ub=M,b_ub=np.ones(len(non)),bounds=(0,None),method='highs')
 assert res.success
 scale=1000000;v=np.maximum(0,np.ceil(-res.ineqlin.marginals*scale)).astype(np.int64);assert np.all(M.T@v>=scale)
 ub=int(sum(v));status='LP excluded' if ub<100*scale else 'LP feasible';rec=dict(i=k,parents=parents,n=n,lp=ub/scale,status=status,dual=[(int(non[j]),int(x)) for j,x in enumerate(v) if x],scale=scale)
 if status!='LP excluded':
  C=CNF(n);X=list(range(1,n+1));W=F[list(q)];groups=[]
  for p in product(range(3),repeat=5):
   I=np.flatnonzero(np.all(W[:,:5]==p,axis=1))
   if len(I):a=[X[j] for j in I];C.atmost(a,1);groups.append([C.count(a,1)])
  C.exact_groups(groups,100)
  for i,j in combinations(range(n),2):
   if D[q[i],q[j]]<3:C.add(-X[i],-X[j])
  f=root/f'aligned-multi-union-{k}.cnf';p=str(f)+'.drat';C.dump(f)
  z=subprocess.run([cad,'-t','15',str(f),p],capture_output=True,text=True)
  if z.returncode==10:
   model={int(x) for l in z.stdout.splitlines() if l.startswith('v ') for x in l[2:].split() if int(x)>0};Z=[q[i] for i in range(n) if i+1 in model]
   assert len(Z)==100 and all(D[a,b]>=3 for a,b in combinations(Z,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,F[w])) for w in Z)+'\n');status='ANSWER'
  elif z.returncode==20:
   try:
    chk=subprocess.run([trim,str(f),p],capture_output=True,text=True,timeout=60);status='UNSAT verified' if 'VERIFIED' in chk.stdout else 'UNSAT unchecked'
   except subprocess.TimeoutExpired:status='UNSAT checker cap'
  else:status='SAT cap'
  if status=='SAT cap':Path(p).unlink(missing_ok=True);f.unlink(missing_ok=True)
  rec['status']=status
 R.append(rec);print(k,'parents',len(parents),'union',n,'LP',round(ub/scale,5),status,'sec',round(time.monotonic()-t0,2),flush=True);Path('/tmp/a373-aligned-multi-union.json').write_text(json.dumps(R))
 if status=='ANSWER':break
