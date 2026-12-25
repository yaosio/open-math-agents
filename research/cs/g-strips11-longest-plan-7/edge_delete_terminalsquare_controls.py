from collections import deque
import random,subprocess,itertools
r=random.Random(81507)
def bfs(n,A):
 D={0:0};P={};q=deque([0])
 while q:
  u=q.popleft()
  for p,e in A:
   if (u>>(p//2)&1)==p%2:
    v=u&~(1<<(e//2))|(e%2)<<(e//2)
    if v not in D:D[v]=D[u]+1;P[v]=(u,e//2);q.append(v)
 return D,P
def controls(n,A,g,L,i,j,op):
 open('terminalsquare-control.rules','w').write(''.join(f'{p} {e}\n'for p,e in A))
 out=subprocess.check_output(['./edge_delete_terminalsquare',str(n),str(L),'terminalsquare-control.rules',str(g),'0','0','',str(i),str(j),str(op)],text=True)
 assert 'FOUND' in out or 'EXHAUSTED' in out,out
 return 'FOUND' in out
pos=[0,0];neg=0;samples=0
for n in (3,4,5,6,7):
 for _ in range(100):
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
  A=r.sample(U,r.randrange(6,min(16,len(U))+1));B=r.sample(A,r.randrange(3,len(A)+1))
  D,P=bfs(n,B)
  for g,L in D.items():
   if L<3:continue
   y,j=P[g];x,i=P[y];w=g^(1<<i);assert i!=j and x==y^(1<<i)
   e=2*i+((g>>i)&1)
   en=[p for p,ee in B if e==ee and ((w>>(p//2))&1)==p%2]
   op=bool(en)
   if op:assert min(D.get(s,100000) for s in (x,y,w,g))>=L-2
   else:
    p=2*j+((x>>j)&1)
    assert [k for k,ee in B if ee==e and ((x>>(k//2))&1)==k%2]==[p]
   if n<=4 and pos[op]<80:
    assert controls(n,A,g,L,i,j,int(op)),(n,A,B,g,L,i,j,op)
    pos[op]+=1
   samples+=1
  if n<=4 and neg<50:
   g=r.randrange(1,1<<n);L=3+((g.bit_count()+1)%2)
   # Enumerate only the actual template subsets; if no reachable distance >= L,
   # both class solvers must refute for every ordered pair.
   possible=False
   for mask in range(1<<len(A)):
    E=[a for k,a in enumerate(A) if mask>>k&1];DD,_=bfs(n,E)
    if DD.get(g,-1)>=L:possible=True;break
   if not possible:
    for i,j in itertools.permutations(range(n),2):
     for op in (0,1):assert not controls(n,A,g,L,i,j,op),(n,A,g,L,i,j,op)
    neg+=1
print('Terminal-square theorem controls',samples,'actual BFS suffixes; exact positive open/closed',pos,'negative templates',neg)
