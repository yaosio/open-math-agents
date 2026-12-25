from collections import deque
import random,itertools,subprocess,tempfile,glob,os
def bfs(n,A):
 d={0:0};q=deque([0])
 while q:
  u=q.popleft()
  for p,e in A:
   if (u>>(p//2)&1)==p%2:
    v=u&~(1<<(e//2))|(e%2)<<(e//2)
    if v not in d:d[v]=d[u]+1;q.append(v)
 return d
r=random.Random(5123);count=0;pos=0;found=0
for n in (3,4):
 for _ in range(40):
  goal=r.randrange(1,1<<n);Ls=[j for j in range(2,1<<n)if j%2==goal.bit_count()%2];L=r.choice(Ls)
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e];A=r.sample(U,r.randrange(4,min(11,len(U))+1))
  masks=[0]*(2*n);C=[[]for _ in masks]
  for p,e in A:masks[e]|=1<<p
  for e in range(2*n):
   if masks[e] and r.randrange(4)==0:C[e].append(masks[e])
  exact=False;ge=False
  for B in itertools.chain.from_iterable(itertools.combinations(A,k)for k in range(len(A)+1)):
   if any(not any(ee==e and c>>p&1 for p,ee in B)for e in range(2*n)for c in C[e]):continue
   d=bfs(n,B).get(goal,-1);exact|=d==L;ge|=d>=L
  with tempfile.TemporaryDirectory(dir='.')as td:
   f=td+'/full.ckpt';p=td+'/term'
   with open(f,'w')as o:
    print(n,L,goal,0,1,file=o)
    for e in range(2*n):print(masks[e],len(C[e]),*C[e],file=o)
   out=subprocess.check_output(['./frontier_terminal_split',f,p],text=True)
   yes=False
   for ck in glob.glob(p+'-h*.ckpt'):
    nn,ll,bits,mask,te,au,c=map(int,open(ck).readline().split())
    o=subprocess.check_output(['./edge_delete_terminal',str(n),str(ll),'full',str(bits),str(mask),'0','0',ck],text=True)
    if 'FOUND TERMINAL' in o:
     yes=True;p2=f'terminal-found-{n}-{ll}-{mask}-{bits}.rules';os.unlink(p2);break
    assert 'EXHAUSTED' in o,o
   assert not exact or yes,(n,L,goal,A,C,out)
   assert not yes or ge,(n,L,goal,A,C,out)
  count+=1;pos+=exact;found+=yes
print('Terminal checkpoint split independent exhaustive controls',count,'exact positives',pos,'valid found',found)
