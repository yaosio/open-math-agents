from pathlib import Path
import numpy as np,json,sys,time
G=Path(sys.argv[1]).read_bytes().splitlines();P=Path(sys.argv[2]);C={i:(e,m)for i,e,m in json.loads(Path(sys.argv[3]).read_text())};O=set(json.loads(Path(sys.argv[4]).read_text()));assert set(C)|O==set(range(len(G))) and not set(C)&O
start=time.time();mn=None
for line in P.open():
 idx,k,*W=map(int,line.split());assert k==len(W)
 if idx in O:continue
 g=G[idx];adj=[set()for _ in range(23)];edges=[];pos=0
 for j in range(1,23):
  for i in range(j):
   if (g[1+pos//6]-63)>>(5-pos%6)&1:adj[i].add(j);adj[j].add(i);edges.append((i,j))
   pos+=1
 m=len(edges);assert m==32
 E={e:i for i,e in enumerate(edges)};H=[np.zeros((m,m),dtype=np.int64)for _ in range(2)]
 # independent enumerate all simple directed paths from each vertex.
 def dfs(path,goal):
  if len(path)==goal+1:
   i=E[tuple(sorted(path[:2]))];j=E[tuple(sorted(path[-2:]))];H[goal-3][i,j]+=1;return
  for v in adj[path[-1]]:
   if v not in path:dfs(path+[v],goal)
 for v in range(23):
  dfs([v],3);dfs([v],4)
 W=np.array(W,dtype=np.int64);J=np.array([1-(((W>>u)^(W>>v))&1)for u,v in edges]);R2=J*(H[0]@J);R3=J*(H[1]@J);D=np.array([132-int(w).bit_count()*(23-int(w).bit_count())for w in W])
 rows=np.vstack((J,-J,R2,-R2,R3,-R3,D));b2=2*H[0].sum(axis=1);b3=H[1].sum(axis=1);rhs=np.r_[np.full(m,5),np.full(m,-5),b2,-b2,b3,-b3,10]
 e,margin=C[idx];score=np.zeros(len(W),dtype=np.int64);v=0;total=0
 if not len(W):assert not e and margin==1;continue
 for a,c in e:assert 0<=a<len(rhs)and c>=0;total+=c;assert total<10**15;score+=c*rows[a];v+=c*int(rhs[a])
 assert 21*int(score.min())-v==margin>0
 mn=margin if mn is None else min(mn,margin)
print('VERIFIED',len(C),'open',len(O),'minMargin',mn,'sec',time.time()-start)
