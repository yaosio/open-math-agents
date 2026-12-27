# Enumerate d16 graphs for t=12, p3=28, p4=0 (19 singleton vertices).
# Contract unique degree-2 vertex to an edge of cubic graph on18, girth>=5;
# subdivide every edge, retain girth>=6. Source nauty geng -d3 -D3 -t -f 18 27:27.
from pathlib import Path
import numpy as np
from collections import Counter
import subprocess
def parse(l):
 n=l[0]-63;bits=[(x-63)>>i&1 for x in l[1:] for i in range(5,-1,-1)];A=np.zeros((n,n),dtype=int);k=0
 for j in range(1,n):
  for i in range(j):A[i,j]=A[j,i]=bits[k];k+=1
 return A
def fmt(A):
 n=len(A);bits=[int(A[i,j])for j in range(1,n)for i in range(j)];bits += [0]*((-len(bits))%6)
 return bytes([n+63]+[63+sum(bits[k+i]<<(5-i)for i in range(6))for k in range(0,len(bits),6)])
G=[];raw=0
for line in Path('/tmp/a21-cubic16.g6').read_bytes().splitlines():
 g=parse(line);assert len(g)==16 and np.all(g.sum(axis=0)==3)
 for u,v in zip(*np.nonzero(np.triu(g,1))):
  h=np.zeros((17,17),dtype=int);h[:16,:16]=g;h[u,v]=h[v,u]=0;h[16,u]=h[u,16]=h[16,v]=h[v,16]=1
  adj=[list(np.nonzero(h[i])[0]) for i in range(17)];ok=True
  # Every root BFS: any non-tree edge to discovered vertex creates cycle;
  # d[y]+d[z]+1 upper bound, so <=5 is sound rejection. Conversely any
  # shortest cycle has some root for which this upper bound <=cycle length.
  for x in range(17):
   d={x:0};p={x:-1};q=[x]
   for y in q:
    if d[y]>=3:continue
    for z in adj[y]:
     if z not in d:d[z]=d[y]+1;p[z]=y;q.append(z)
     elif p[y]!=z and p.get(z)!=y and d[y]+d[z]+1<=5:ok=False
   if not ok:break
  if not ok:continue
  raw+=1;G.append(fmt(h))
print('expanded valid',raw)
# Canonical labeling -g output; deduplicate.
p=subprocess.run(['toolchain/nauty/nauty2_9_3/labelg','-q'],input=b'\n'.join(G)+b'\n',stdout=subprocess.PIPE,check=True);gs=sorted(set(p.stdout.splitlines()));print('canonical',len(gs))
hist=Counter();inf=[]
for l in gs:
 A=parse(l);M=20*np.eye(17)+np.ones((17,17))-12*A;ev=np.linalg.eigvalsh(M);k=np.count_nonzero(ev< -1e-8);hist[k]+=1;inf.append((k,l))
print('negative eigenvalue histogram (exploratory)',hist)
Path('a21-binary-code/experiments/t12-d16-graphs-r1.g6').write_bytes(b'\n'.join(gs)+b'\n')
