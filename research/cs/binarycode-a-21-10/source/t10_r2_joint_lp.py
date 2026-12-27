# Exact LP separating certificates for all 23 singleton rows of the saturated
# r2/p25/q19 family. Does not assume a particular residual quotient kernel.
import json,sys,time
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from itertools import combinations
graphs=Path(sys.argv[1]).read_bytes().splitlines()
patterns={int(l.split()[0]):list(map(int,l.split()[2:])) for l in Path(sys.argv[2]).read_text().splitlines()}
ids=json.loads(Path(sys.argv[3]).read_text());tag=sys.argv[4]
out=[];opens=[];start=time.time()
for idx in ids:
 g=graphs[idx];n=g[0]-63;assert n==19
 adj=[set()for _ in range(n)];k=0
 for j in range(1,n):
  for i in range(j):
   if ((g[1+k//6]-63)>>(5-k%6))&1:adj[i].add(j);adj[j].add(i)
   k+=1
 # Endpoints 19,20 and 21,22. Orient all columns to total wt12.
 W=sorted(set(w|(e<<19) for raw in patterns[idx] for w in (raw,raw^((1<<19)-1)) for e in range(16) if w.bit_count()+e.bit_count()==12))
 V=np.array(W,dtype=np.int64);AA=[];bb=[]
 def add(row,lo,hi):AA.extend([row,-row]);bb.extend([hi,-lo])
 cat=(((V>>19^V>>20)&1)==0).astype(np.int64)+2*(((V>>21^V>>22)&1)==0).astype(np.int64)
 for c,goal in enumerate([16,2,2,1]):add((cat==c).astype(np.int64),goal,goal)
 for i,j in combinations(range(23),2):
  d=((V>>i)^(V>>j))&1
  if (i,j) in [(19,20),(21,22)]:lo=hi=18
  elif j<19 and j in adj[i]:lo=hi=16
  elif j<19 and adj[i]&adj[j]:lo=hi=10
  else:lo,hi=10,14
  add(d,lo,hi)
 AA=np.array(AA,dtype=np.int64);bb=np.array(bb,dtype=np.int64);m=len(W)
 if m==0:out.append([idx,W,[],1]);continue
 r=linprog(np.r_[np.zeros(m),1.],A_ub=np.column_stack((AA,-np.ones(len(bb)))),b_ub=bb,A_eq=np.r_[np.ones(m),0][None,:],b_eq=[21],bounds=(0,None),method='highs');assert r.success,r.message
 y=np.maximum(0,np.rint(-r.ineqlin.marginals*10000000)).astype(np.int64);gap=21*int((y@AA).min())-int(y@bb)
 if gap>0:out.append([idx,W,[(i,int(c))for i,c in enumerate(y)if c],gap])
 else:opens.append(idx)
 print(idx,'patterns',m,'gap',gap,'closed' if gap>0 else 'open','sec',round(time.time()-start,3),flush=True)
Path(f'a21-binary-code/experiments/t10-r2-joint-certs-{tag}.json').write_text(json.dumps(out))
Path(f'a21-binary-code/experiments/t10-r2-joint-open-{tag}.json').write_text(json.dumps(opens))
print('DONE',len(out),'open',opens,'sec',time.time()-start)
