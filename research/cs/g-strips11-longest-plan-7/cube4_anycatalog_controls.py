from pathlib import Path
import random,subprocess,itertools
from rank_sat import bfs
rng=random.Random(191);U=[(p,e)for p in range(8)for e in range(8)if p!=e]
def translate(A,s):return {(p^((s>>(p//2))&1),e^((s>>(e//2))&1))for p,e in A}
rows=[];truth=[]
for i in range(50):
 A=rng.sample(U,rng.randrange(7,11));best=0
 for j in range(len(A)+1):
  for B in itertools.combinations(A,j):
   for start in range(16):
    D,g,_=bfs(4,translate(B,start));best=max(best,D[g])
 a=[sum(1<<p for p,ee in A if ee==e)for e in range(8)];rows.append(' '.join(map(str,a)));truth.append(best)
for i in range(500):
 A=set(rng.sample(U,rng.randrange(8,56)));best=max(max(bfs(4,translate(A,start))[0].values())for start in range(16))
 rows.append(' '.join(map(str,[sum(1<<p for p,ee in A if ee==e)for e in range(8)])));truth.append(best)
p=subprocess.run(['./cube4_anycatalog_query'],input='\n'.join(rows)+'\n',capture_output=True,text=True,check=True)
caps=[int(l.split()[1])for l in p.stdout.splitlines()if l.startswith('cap ')];assert len(caps)==len(truth) and all(c>=t for c,t in zip(caps,truth))
print('Any-start catalog: 50 exhaustive-subset templates, 500 random full graphs; no underestimated maxima.')
