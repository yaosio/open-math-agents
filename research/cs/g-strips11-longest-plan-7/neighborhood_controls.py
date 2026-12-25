from rank_sat import bfs
import random,subprocess,itertools,time
from pathlib import Path
rng=random.Random(12);N=3;U=[(p,e)for p in range(2*N)for e in range(2*N)if p!=e];cnt=0;positive=0;start=time.monotonic()
for i in range(24):
 base=set(rng.sample(U,rng.randrange(3,9)));k=i%2;L=3+2*(i%3);f=Path('small-neighborhood-test.rules');f.write_text(''.join(f'{p} {e}\n'for p,e in sorted(base)))
 best=0
 for j in range(len(base)+1):
  for C in itertools.combinations(sorted(base),j):
   for kk in range(k+1):
    for D in itertools.combinations(sorted(set(U)-base),kk):
     d,g,_=bfs(N,set(C)|set(D));best=max(best,d[g])
 yes=False
 for g in range(1,1<<N):
  if g.bit_count()%2!=L%2:continue
  p=subprocess.run(['./twofront_neighborhood',str(N),str(L),'100000','1','2',str(f),str(g),str(k)],capture_output=True,text=True,check=True)
  assert not any(int(z.split()[5])>int(z.split()[7])for z in p.stdout.splitlines()if z.startswith('depth'))
  if 'FOUND' in p.stdout:yes=True;break
 assert yes==(best>=L),(i,base,k,L,best,yes)
 cnt+=1;positive+=yes
print('Independent exhaustive small-neighborhood controls',cnt,'positive',positive,'seconds',time.monotonic()-start)
