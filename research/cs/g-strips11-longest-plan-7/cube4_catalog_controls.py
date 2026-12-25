from pathlib import Path
import subprocess,random,itertools
from rank_sat import bfs
rng=random.Random(643);n=4;U=[(p,e)for p in range(8)for e in range(8)if p!=e]
rows=[];truth=[]
for i in range(100):
 A=rng.sample(U,rng.randrange(7,13));g=rng.randrange(1,16);best=0
 for j in range(len(A)+1):
  for B in itertools.combinations(A,j):
   D,_,_=bfs(n,B)
   if g in D:best=max(best,D[g])
 a=[sum(1<<p for p,ee in A if ee==e)for e in range(8)];rows.append(' '.join(map(str,[g]+a)));truth.append(best)
p=subprocess.run(['./cube4_catalog_query'],input='\n'.join(rows)+'\n',capture_output=True,text=True,check=True)
caps=list(map(int,p.stdout.split()));assert len(caps)==len(truth) and all(c>=t for c,t in zip(caps,truth))
# Every actual full graph distance is bounded, across many random dense graphs.
rows=[];truth=[]
for i in range(2000):
 A=set(rng.sample(U,rng.randrange(12,56)));D,g,_=bfs(n,A)
 if not g:continue
 rows.append(' '.join(map(str,[g]+[sum(1<<p for p,ee in A if ee==e)for e in range(8)])));truth.append(D[g])
p=subprocess.run(['./cube4_catalog_query'],input='\n'.join(rows)+'\n',capture_output=True,text=True,check=True)
caps2=list(map(int,p.stdout.split()));assert len(caps2)==len(truth) and all(c>=t for c,t in zip(caps2,truth))
print('Catalog controls: 100 exhaustive-subset templates and',len(truth),'random full graphs; no underestimated distances.')
