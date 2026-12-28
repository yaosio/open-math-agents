# For no d12 and <=1 leaf all d16 paths of length3 or4 have endpoint
# distance10, so outer edge overlaps exactly2 or1, respectively.
from pathlib import Path
import numpy as np,sys,time,json,math
from scipy.optimize import linprog
G=Path(sys.argv[1]).read_bytes().splitlines();P=Path(sys.argv[2]);tag=sys.argv[3]
start=time.time();cert=[];opens=[]
for raw in P.open():
 idx,nn,*W=map(int,raw.split());assert nn==len(W);g=G[idx];n=23;adj=[set()for _ in range(n)];edges=[];k=0
 for j in range(1,n):
  for i in range(j):
   if (g[1+k//6]-63)>>(5-k%6)&1:adj[i].add(j);adj[j].add(i);edges.append((i,j))
   k+=1
 if not nn:cert.append([idx,[],1]);continue
 eid={e:i for i,e in enumerate(edges)};m=len(edges);H=[np.zeros((m,m),dtype=np.int64)for _ in range(2)]
 # Count paths starting with each oriented edge and ending after two or three more.
 for ei,(a,b) in enumerate(edges):
  for u,v in [(a,b),(b,a)]:
   for w in adj[v]-{u}:
    for z in adj[w]-{u,v}:
     g2=eid[tuple(sorted((w,z)))];H[0][ei,g2]+=1
     for t in adj[z]-{u,v,w}:
      g3=eid[tuple(sorted((z,t)))];H[1][ei,g3]+=1
 W=np.array(W,dtype=np.int64);i,j=np.array(edges).T;J=1-(((W[None,:]>>i[:,None])^(W[None,:]>>j[:,None]))&1)
 R2=J*(H[0]@J);R3=J*(H[1]@J);D=np.array([132-int(w).bit_count()*(23-int(w).bit_count())for w in W])
 AA=np.vstack((J,-J,R2,-R2,R3,-R3,D));b2=2*H[0].sum(axis=1);b3=H[1].sum(axis=1);bb=np.r_[np.full(m,5),np.full(m,-5),b2,-b2,b3,-b3,10]
 sol=linprog(np.r_[np.zeros(nn),1.],A_ub=np.column_stack((AA,-np.ones(len(bb)))),b_ub=bb,A_eq=np.r_[np.ones(nn),0][None,:],b_eq=[21],bounds=(0,None),method='highs-ds');assert sol.success
 y0=np.maximum(0,-sol.ineqlin.marginals);accepted=False
 for scale in (1,4,16,64,256,1024,4096,16384,65536,1000000,10000000):
  y=np.rint(y0*scale).astype(np.int64);gap=21*int((y@AA).min())-int(y@bb)
  if gap>0:
   v=[(i,int(c))for i,c in enumerate(y)if c];gcd=math.gcd(*[c for _,c in v]);assert gap%gcd==0;cert.append([idx,[[i,c//gcd]for i,c in v],gap//gcd]);accepted=True;break
 if not accepted:opens.append(idx)
 if (len(cert)+len(opens))%1000==0:print('idx',idx,'closed',len(cert),'open',len(opens),'sec',time.time()-start,flush=True)
assert len(cert)+len(opens)==len(G)
Path(f'a21-binary-code/experiments/p32-no12-path-certs-{tag}.json').write_text(json.dumps(cert,separators=(',',':')))
Path(f'a21-binary-code/experiments/p32-no12-path-open-{tag}.json').write_text(json.dumps(opens))
print('DONE',tag,'closed',len(cert),'open',len(opens),'ids',opens[:100],'seconds',time.time()-start)
