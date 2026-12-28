# Independent exact certificate replay. Construct the line-graph distance-two
# path multiplicities from each outer edge, rather than middle-edge loops.
from pathlib import Path
import numpy as np,sys,json,time
G=Path(sys.argv[1]).read_bytes().splitlines();P=Path(sys.argv[2]);cert=json.loads(Path(sys.argv[3]).read_text());op=set(json.loads(Path(sys.argv[4]).read_text()));budget=int(sys.argv[5])if len(sys.argv)>5 else 16
assert len(cert)+len(op)==len(G);C={i:(e,m)for i,e,m in cert};assert len(C)==len(cert) and not set(C)&op and set(C)|op==set(range(len(G)))
start=time.time();minimum=None
for raw in P.open():
 idx,nn,*W=map(int,raw.split());assert len(W)==nn
 if idx in op:continue
 e,margin=C[idx];g=G[idx];n=g[0]-63;assert n==21;adj=[set()for _ in range(n)];edges=[];k=0
 for j in range(1,n):
  for i in range(j):
   if ((g[1+k//6]-63)>>(5-k%6))&1:edges.append((i,j));adj[i].add(j);adj[j].add(i)
   k+=1
 if not nn:assert not e and margin==1;continue
 m=len(edges);assert m==28
 eid={x:i for i,x in enumerate(edges)};H=np.zeros((m,m),dtype=np.int64)
 for i,(u,v) in enumerate(edges):
  for x,z in ((u,v),(v,u)):
   for y in adj[x]-{z}:
    for a in adj[y]-{x}:
     if a==z:raise AssertionError('triangle')
     H[i,eid[tuple(sorted((y,a)))]]+=1
 assert np.array_equal(H,H.T)
 W=np.array(W,dtype=np.int64);J=np.array([1-(((W>>u)^(W>>v))&1)for u,v in edges]);R=J*(H@J)
 E=np.array([10-min(int(w).bit_count(),21-int(w).bit_count())for w in W],dtype=np.int64);score=np.zeros(nn,dtype=np.int64);rhs=0;total=0
 for a,c in e:
  assert 0<=a<3*m+4 and type(c)==int and c>=0;total+=c;assert total<10**15
  if a<m:score+=c*J[a];rhs+=5*c
  elif a<2*m:score-=c*J[a-m];rhs-=5*c
  elif a<3*m:score-=c*R[a-2*m];rhs-=2*c*int(H[a-2*m].sum())
  else:
   v=a-3*m;D=E*(E+1)-2*np.maximum(E-v,0);score+=c*D;rhs+=(budget+6*v)*c
 assert 21*int(score.min())-rhs==margin>0
 minimum=margin if minimum is None else min(minimum,margin)
print('VERIFIED',len(C),'open',len(op),'minMargin',minimum,'seconds',time.time()-start)
