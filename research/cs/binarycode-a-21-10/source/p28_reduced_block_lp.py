# Full pair LP on the independently replayable reduced 18-column/3-column blocks.
from pathlib import Path
import numpy as np,sys,time,json,math
from scipy.optimize import linprog
from itertools import combinations
G=Path(sys.argv[1]).read_bytes().splitlines();R={int(l.split()[0]):list(map(int,l.split()[1:]))for l in Path(sys.argv[2]).read_text().splitlines()};sel=set(json.loads(Path(sys.argv[3]).read_text()));tag=sys.argv[4]
start=time.time();cert=[];opens=[];struct=0
for idx in sorted(sel):
 if idx not in R:cert.append([idx,[],1]);struct+=1;continue
 row=R[idx];m,h=row[:2];rest=row[2:2+m];triples=[row[j:j+4]for j in range(2+m,len(row),4)];assert len(triples)==h
 g=G[idx];n=21;adj=[set()for _ in range(n)];k=0
 for j in range(1,n):
  for i in range(j):
   if (g[1+k//6]-63)>>(5-k%6)&1:adj[i].add(j);adj[j].add(i)
   k+=1
 pairs=list(combinations(range(n),2));i,j=np.array(pairs).T
 W=np.array(rest,dtype=np.int64);V=((W[None,:]>>i[:,None])^(W[None,:]>>j[:,None]))&1;D=np.array([110-int(w).bit_count()*(21-int(w).bit_count())for w in W])
 C=np.array([t[:3]for t in triples],dtype=np.int64);Z=(((C[None,:,:]>>i[:,None,None])^(C[None,:,:]>>j[:,None,None]))&1).sum(axis=2)
 lo=np.array([16 if v in adj[u]else 10 for u,v in pairs]);hi=np.array([a if v in adj[u]or adj[u]&adj[v]else 14 for a,(u,v) in zip(lo,pairs)])
 X=np.vstack((V,-V,D));Y=np.vstack((Z,-Z,np.array([t[3]for t in triples])));bb=np.r_[hi,-lo,2];AA=np.column_stack((X,Y))
 eq=np.array([[1]*m+[0]*h+[0],[0]*m+[1]*h+[0]])
 sol=linprog(np.r_[np.zeros(m+h),1.],A_ub=np.column_stack((AA,-np.ones(len(bb)))),b_ub=bb,A_eq=eq,b_eq=[18,1],bounds=(0,None),method='highs-ds');assert sol.success
 y0=np.maximum(0,-sol.ineqlin.marginals);accepted=False
 for scale in (1,4,16,64,256,1024,4096,16384,65536,1000000,10000000):
  y=np.rint(y0*scale).astype(np.int64);gap=18*int((y@X).min())+int((y@Y).min())-int(y@bb)
  if gap>0:
   v=[(i,int(c))for i,c in enumerate(y)if c];gcd=math.gcd(*[c for _,c in v]);assert gap%gcd==0;cert.append([idx,[[i,c//gcd]for i,c in v],gap//gcd]);accepted=True;break
 if not accepted:opens.append(idx)
 if (len(cert)+len(opens))%500==0:print('idx',idx,'closed',len(cert),'open',len(opens),'struct',struct,'sec',time.time()-start,flush=True)
assert len(cert)+len(opens)==len(sel)
Path(f'a21-binary-code/experiments/p28-block-certs-{tag}.json').write_text(json.dumps(cert,separators=(',',':')))
Path(f'a21-binary-code/experiments/p28-block-open-{tag}.json').write_text(json.dumps(opens))
print('DONE',tag,'closed',len(cert),'open',len(opens),'structural',struct,'ids',opens[:100],'seconds',time.time()-start)
