from collections import deque
import random,subprocess,itertools
r=random.Random(81512)
def adj(n,A,u):
 return {(u^(1<<(e//2)),e) for p,e in A if u>>(p//2)&1==p%2 and u>>(e//2)&1!=e%2}
def bfs(n,A):
 D={0:0};q=deque([0])
 while q:
  u=q.popleft()
  for v,e in adj(n,A,u):
   if v not in D:D[v]=D[u]+1;q.append(v)
 return D
count=pos=0
for n in (2,3,4):
 for _ in range(50):
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
  A=r.sample(U,r.randrange(3,min(11,len(U))+1));B=r.sample(A,r.randrange(1,len(A)+1))
  E=[(u,e)for u in range(1<<n)for v,e in adj(n,B,u)]
  if not E:continue
  R=r.sample(E,r.randrange(1,min(8,len(E))+1))
  g=r.randrange(1,1<<n);L=r.randrange(1,1<<n)
  if L%2!=g.bit_count()%2:L+=1
  if L>=1<<n:L-=2
  if L<=0:continue
  good=False
  for m in range(1<<len(A)):
   C=[p for j,p in enumerate(A)if m>>j&1]
   if not all(any(e==ee for _,ee in adj(n,C,u))for u,e in R):continue
   if bfs(n,C).get(g,-1)>=L:good=True;break
  open('reqedge-control.rules','w').write(''.join(f'{p} {e}\n'for p,e in A))
  open('reqedge-control.edges','w').write(''.join(f'{u} {e}\n'for u,e in R))
  out=subprocess.check_output(['./edge_delete_requirededges',str(n),str(L),str(g),'reqedge-control.edges','0','0','reqedge-control.rules'],text=True)
  assert ('FOUND' in out)==good and ('FOUND' in out or 'EXACT' in out),(n,A,R,g,L,good,out)
  count+=1;pos+=good
print('Required-edge independent subset controls',count,'positive',pos)
