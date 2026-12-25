from collections import deque
import random,itertools,subprocess,re,os
def bfs(n,A):
 d={0:0};q=deque([0])
 while q:
  u=q.popleft()
  for p,e in A:
   if (u>>(p//2)&1)==p%2:
    v=u&~(1<<(e//2))|(e%2)<<(e//2)
    if v not in d:d[v]=d[u]+1;q.append(v)
 return d
rng=random.Random(930);count=0;exact=0;found=0
for n in (2,3,4):
 for _ in range(50):
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
  A=rng.sample(U,rng.randrange(3,min(12,len(U))+1))
  mask=rng.randrange(1,1<<n);g=rng.randrange(1,1<<n)&mask
  if not g:g=mask&-mask
  L=rng.randrange(1,1<<n)
  possible=set()
  for B in itertools.chain.from_iterable(itertools.combinations(A,k)for k in range(len(A)+1)):
   d=bfs(n,B);v=min((l for u,l in d.items()if u&mask==g),default=999)
   if v!=999:possible.add(v)
  open('partialgoal-control.rules','w').write(''.join(f'{p} {e}\n'for p,e in A))
  out=subprocess.check_output(['./edge_delete_partialgoal',str(n),str(L),'partialgoal-control.rules',str(g),str(mask),'0','0'],text=True)
  yes='FOUND PARTIAL' in out
  if L in possible:assert yes,(n,A,mask,g,L,possible,out);exact+=1
  if yes:
   assert 'full eccentricity' in out
   p=f'partial-found-{n}-{L}-{mask}-{g}.rules';B=[tuple(map(int,l.split()))for l in open(p)]
   d=bfs(n,B);v=min((l for u,l in d.items()if u&mask==g),default=999)
   assert v!=999 and v>=L and set(B)<=set(A),(n,A,mask,g,L,out)
   os.unlink(p);found+=1
  else:assert 'EXHAUSTED' in out,out
  count+=1
print('Partial-goal controls',count,'exact-target positives',exact,'valid outputs',found)
