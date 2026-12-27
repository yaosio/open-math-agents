from pathlib import Path
import numpy as np,sys,time
from scipy.optimize import linprog
G=Path(sys.argv[1]).read_bytes().splitlines();P=Path(sys.argv[2]).read_text().splitlines();mode=sys.argv[3];lim=int(sys.argv[4])if len(sys.argv)>4 else 100;start=time.time();closed=0
for raw in P[:lim]:
 idx,nn,*W=map(int,raw.split());g=G[idx];n=23;adj=[set()for _ in range(n)];edges=[];k=0
 for j in range(1,n):
  for i in range(j):
   if (g[1+k//6]-63)>>(5-k%6)&1:adj[i].add(j);adj[j].add(i);edges.append((i,j))
   k+=1
 eid={e:i for i,e in enumerate(edges)};paths=[];middle=[]
 for a,b in edges:
  for x in adj[a]-{b}:
   for y in adj[b]-{a}:paths.append((eid[tuple(sorted((a,x)))],eid[tuple(sorted((b,y)))]));middle.append(eid[a,b])
 W=np.array(W,dtype=np.int64);i,j=np.array(edges).T;agree=1-(((W[None,:]>>i[:,None])^(W[None,:]>>j[:,None]))&1);a,b=np.array(paths).T;co=agree[a]*agree[b];D=np.array([n//2*(n-n//2)-int(w).bit_count()*(n-int(w).bit_count())for w in W])
 if mode=='all':R=co;rhs=np.full(len(paths),2)
 elif mode=='outer':
  groups=[(a==i)|(b==i)for i in range(len(edges))];R=np.array([co[g].sum(axis=0)for g in groups]);rhs=np.array([2*g.sum()for g in groups])
 elif mode=='middle':
  mm=np.array(middle);groups=[mm==i for i in range(len(edges))];R=np.array([co[g].sum(axis=0)for g in groups]);rhs=np.array([2*g.sum()for g in groups])
 elif mode=='both':
  mm=np.array(middle);groups=[(a==i)|(b==i)for i in range(len(edges))]+[mm==i for i in range(len(edges))];R=np.array([co[g].sum(axis=0)for g in groups]);rhs=np.array([2*g.sum()for g in groups])
 else:raise ValueError(mode)
 AA=np.vstack((agree,-agree,-R,D));bb=np.r_[np.full(len(edges),5),np.full(len(edges),-5),-rhs,14]
 sol=linprog(np.r_[np.zeros(nn),1.],A_ub=np.column_stack((AA,-np.ones(len(bb)))),b_ub=bb,A_eq=np.r_[np.ones(nn),0][None,:],b_eq=[21],bounds=(0,None),method='highs-ds');assert sol.success
 y=np.maximum(0,np.rint(-sol.ineqlin.marginals*10000000)).astype(np.int64);gap=21*int((y@AA).min())-int(y@bb)
 if gap>0:closed+=1
print(mode,'closed',closed,'of',lim,'sec',time.time()-start)
