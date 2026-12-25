from pathlib import Path
from rank_sat import bfs
import random,itertools,time,subprocess
rng=random.Random(621);t=time.monotonic();nn=0;yes=0
for n in (2,3,4):
 U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
 for i in range(40):
  A=rng.sample(U,rng.randrange(3,min(12,len(U))+1))
  L=rng.randrange(2,1<<n)
  f=Path('delete-small-test.rules');f.write_text(''.join(f'{p} {e}\n'for p,e in A))
  best=0
  for j in range(len(A)+1):
   for B in itertools.combinations(A,j):
    F,g,_=bfs(n,B);best=max(best,F[g])
  for exe in ('edge_delete_interval','edge_delete_subsegments','edge_delete_controller','edge_delete_guided'):
   p=subprocess.run(['./'+exe,str(n),str(L),str(f)],capture_output=True,text=True,check=True)
   assert ('FOUND' in p.stdout)==(best>=L),(n,A,L,best,p.stdout)
   assert 'FOUND' in p.stdout or 'EXHAUSTED' in p.stdout
  nn+=1;yes+=best>=L
print('Exact independent template controls',nn,'positive',yes,'both implementations agree, seconds',time.monotonic()-t)
