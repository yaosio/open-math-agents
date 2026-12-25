from collections import deque
import random,subprocess,itertools
r=random.Random(851);count=0
def bfs(n,A):
 D={0:0};P={};q=deque([0])
 while q:
  u=q.popleft()
  for p,e in A:
   if (u>>(p//2)&1)==p%2:
    v=u&~(1<<(e//2))|(e%2)<<(e//2)
    if v not in D:D[v]=D[u]+1;P[v]=(u,e//2);q.append(v)
 return D,P
for n in (3,4):
 for _ in range(60):
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e];A=r.sample(U,r.randrange(5,min(12,len(U))+1));B=r.sample(A,r.randrange(3,len(A)+1))
  D,P=bfs(n,B);g=max(D,key=D.get);L=D[g]
  if not L:continue
  counts=[0]*n;u=g
  while u:v,i=P[u];counts[i]+=1;u=v
  open('countcapacity-control.rules','w').write(''.join(f'{p} {e}\n'for p,e in A))
  out=subprocess.check_output(['./edge_delete_countcapacity',str(n),str(L),'countcapacity-control.rules',str(g),'0','0','',','.join(map(str,counts))],text=True)
  assert 'FOUND' in out,(n,A,B,g,L,counts,out);count+=1
print('Count-profile independent witness controls',count,'all retained')
