# Exact LP separation over d16 agreement-matchings, grouped length-three paths.
# Input graph6, exact all-wedge column patterns, output sparse integer duals.
from pathlib import Path
import numpy as np,sys,time,json,math
from scipy.optimize import linprog
G=Path(sys.argv[1]).read_bytes().splitlines();P=Path(sys.argv[2]);tag=sys.argv[3];budget=int(sys.argv[4])if len(sys.argv)>4 else 16
start=time.time();cert=[];opens=[]
for raw in P.open():
 idx,nn,*W=map(int,raw.split());assert nn==len(W);g=G[idx];n=g[0]-63;adj=[set()for _ in range(n)];edges=[];k=0
 for j in range(1,n):
  for i in range(j):
   if (g[1+k//6]-63)>>(5-k%6)&1:adj[i].add(j);adj[j].add(i);edges.append((i,j))
   k+=1
 if not nn:cert.append([idx,[],1]);continue
 eid={e:i for i,e in enumerate(edges)};paths=[]
 for a,b in edges:
  for x in sorted(adj[a]-{b}):
   for y in sorted(adj[b]-{a}):paths.append((eid[tuple(sorted((a,x)))],eid[tuple(sorted((b,y)))]))
 W=np.array(W,dtype=np.int64);i,j=np.array(edges).T;agree=1-(((W[None,:]>>i[:,None])^(W[None,:]>>j[:,None]))&1);a,b=np.array(paths).T;co=agree[a]*agree[b];D=np.array([n//2*(n-n//2)-int(w).bit_count()*(n-int(w).bit_count())for w in W])
 groups=[(a==i)|(b==i)for i in range(len(edges))];R=np.array([co[g].sum(axis=0)for g in groups]);rhs=np.array([2*g.sum()for g in groups])
 if n==21:
  E=np.array([10-min(int(w).bit_count(),21-int(w).bit_count())for w in W],dtype=np.int64)
  AA=np.vstack((agree,-agree,-R,*[E*(E+1)-2*np.maximum(E-v,0)for v in range(4)]));bb=np.r_[np.full(len(edges),5),np.full(len(edges),-5),-rhs,budget,budget+6,budget+12,budget+18]
 else:AA=np.vstack((agree,-agree,-R,D));bb=np.r_[np.full(len(edges),5),np.full(len(edges),-5),-rhs,budget]
 sol=linprog(np.r_[np.zeros(nn),1.],A_ub=np.column_stack((AA,-np.ones(len(bb)))),b_ub=bb,A_eq=np.r_[np.ones(nn),0][None,:],b_eq=[21],bounds=(0,None),method='highs-ds');assert sol.success
 y0=np.maximum(0,-sol.ineqlin.marginals);accepted=False
 for scale in (1,4,16,64,256,1024,4096,16384,65536,1000000,10000000):
  y=np.rint(y0*scale).astype(np.int64)
  gap=21*int((y@AA).min())-int(y@bb)
  if gap>0:
   v=[(i,int(c))for i,c in enumerate(y)if c];gcd=math.gcd(*[c for _,c in v]);assert gap%gcd==0
   cert.append([idx,[[i,c//gcd]for i,c in v],gap//gcd]);accepted=True;break
 if not accepted:opens.append(idx)
 if (len(cert)+len(opens))%1000==0:print('idx',idx,'closed',len(cert),'open',len(opens),'sec',round(time.time()-start,3),flush=True)
assert len(cert)+len(opens)==len(G)
Path(f'a21-binary-code/experiments/p33-path-certs-{tag}.json').write_text(json.dumps(cert,separators=(',',':')))
Path(f'a21-binary-code/experiments/p33-path-open-{tag}.json').write_text(json.dumps(opens))
print('DONE',tag,'closed',len(cert),'open',len(opens),'ids',opens[:100],'seconds',time.time()-start,flush=True)
