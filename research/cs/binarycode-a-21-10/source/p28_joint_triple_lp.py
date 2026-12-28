# Two-block exact separation: 18 disagreeing columns plus one C triple.
# The three agreement-coordinate columns are constrained as a whole.
from pathlib import Path
import numpy as np,sys,time,json,math
from scipy.optimize import linprog
G=Path(sys.argv[1]).read_bytes().splitlines();P=Path(sys.argv[2]);T={int(l.split()[0]):list(map(int,l.split()[2:]))for l in Path(sys.argv[3]).read_text().splitlines()};tag=sys.argv[4]
start=time.time();cert=[];opens=[];tri=0
for raw in P.open():
 idx,nn,*W=map(int,raw.split());assert nn==len(W);g=G[idx];n=21;adj=[set()for _ in range(n)];edges=[];k=0
 for j in range(1,n):
  for i in range(j):
   if (g[1+k//6]-63)>>(5-k%6)&1:adj[i].add(j);adj[j].add(i);edges.append((i,j))
   k+=1
 eid={e:i for i,e in enumerate(edges)};paths=[]
 for a,b in edges:
  for x in sorted(adj[a]-{b}):
   for y in sorted(adj[b]-{a}):paths.append((eid[tuple(sorted((a,x)))],eid[tuple(sorted((b,y)))]))
 lookup={w:i for i,w in enumerate(W)};triples=[tuple(T[idx][j:j+4])for j in range(0,len(T[idx]),4)] if idx in T else []
 triples=[t for t in triples if all(w in lookup for w in t[:3])]
 tri+=len(triples)
 rest=[i for i,w in enumerate(W)if 110-w.bit_count()*(21-w.bit_count())<=2]
 if not triples or not rest:cert.append([idx,[],1]);continue
 W=np.array(W,dtype=np.int64);i,j=np.array(edges).T;agree=1-(((W[None,:]>>i[:,None])^(W[None,:]>>j[:,None]))&1);a,b=np.array(paths).T;co=agree[a]*agree[b];D=np.array([110-int(w).bit_count()*(21-int(w).bit_count())for w in W])
 groups=[(a==i)|(b==i)for i in range(len(edges))];R=np.array([co[g].sum(axis=0)for g in groups]);rhs=np.array([2*g.sum()for g in groups]);A=np.vstack((agree,-agree,-R,D));bb=np.r_[np.full(len(edges),5),np.full(len(edges),-5),-rhs,2]
 X=A[:,rest];Z=np.column_stack([A[:,[lookup[w]for w in t[:3]]].sum(axis=1)for t in triples]);Z[-1]=[t[3]for t in triples];AA=np.column_stack((X,Z));m=len(rest);h=len(triples)
 eq=np.array([[1]*m+[0]*h+[0],[0]*m+[1]*h+[0]])
 sol=linprog(np.r_[np.zeros(m+h),1.],A_ub=np.column_stack((AA,-np.ones(len(bb)))),b_ub=bb,A_eq=eq,b_eq=[18,1],bounds=(0,None),method='highs-ds');assert sol.success
 y0=np.maximum(0,-sol.ineqlin.marginals);accepted=False
 for scale in (1,4,16,64,256,1024,4096,16384,65536,1000000,10000000):
  y=np.rint(y0*scale).astype(np.int64);gap=18*int((y@X).min())+int((y@Z).min())-int(y@bb)
  if gap>0:
   v=[(i,int(c))for i,c in enumerate(y)if c];gcd=math.gcd(*[c for _,c in v]);assert gap%gcd==0;cert.append([idx,[[i,c//gcd]for i,c in v],gap//gcd]);accepted=True;break
 if not accepted:opens.append(idx)
 if (len(cert)+len(opens))%1000==0:print('idx',idx,'closed',len(cert),'open',len(opens),'sec',time.time()-start,flush=True)
assert len(cert)+len(opens)==len(G)
Path(f'a21-binary-code/experiments/p28-joint-triple-certs-{tag}.json').write_text(json.dumps(cert,separators=(',',':')))
Path(f'a21-binary-code/experiments/p28-joint-triple-open-{tag}.json').write_text(json.dumps(opens))
print('DONE',tag,'closed',len(cert),'open',len(opens),'triples',tri,'ids',opens[:100],'seconds',time.time()-start)
