from pathlib import Path
from collections import deque
import random,itertools,subprocess,tempfile
from frontier_screen import read
r=random.Random(801);count=0;split=0
def bfs(n,A):
 d={0:0};q=deque([0])
 while q:
  u=q.popleft()
  for p,e in A:
   if (u>>(p//2)&1)==p%2:
    v=u&~(1<<(e//2))|(e%2)<<(e//2)
    if v not in d:d[v]=d[u]+1;q.append(v)
 return d
for n in (3,4):
 for _ in range(12):
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e];A=r.sample(U,r.randrange(4,min(11,len(U))+1))
  g=r.randrange(1,1<<n);L=r.choice([i for i in range(1,1<<n)if i%2==g.bit_count()%2]);a=[0]*(2*n)
  for p,e in A:a[e]|=1<<p
  can=False
  for B in itertools.chain.from_iterable(itertools.combinations(A,k)for k in range(len(A)+1)):
   if bfs(n,B).get(g,-1)==L:can=True;break
  with tempfile.TemporaryDirectory(dir='.')as td:
   inp=td+'/in.ckpt';out=td+'/out.ckpt'
   with open(inp,'w')as f:
    print(n,L,g,0,1,file=f)
    for e in range(2*n):print(a[e],0,file=f)
   o=subprocess.check_output(['python','parallel_frontier.py',inp,out,'--workers','2','--chunk','2','--seconds','20'],text=True)
   found='FOUND 'in o
   if can:assert found,(n,g,L,A,o)
   if not found:assert 'DONE' in o and not read(out)[1],o
   if 'replaced by' in o:split+=1
  count+=1
# Check an interrupted bounded run preserves and resumes an exact frontier.
with tempfile.TemporaryDirectory(dir='.')as td:
 inp=td+'/in.ckpt';out=td+'/out.ckpt';out2=td+'/resume.ckpt'
 with open(inp,'w')as f:
  print(5,29,1,1,1,file=f)
  for e in range(10):print(1023^(1<<e),0,file=f)
 a=subprocess.check_output(['python','parallel_frontier.py',inp,out,'--workers','2','--chunk','50','--max-visits','100'],text=True)
 if 'FOUND' not in a:
  assert 'UNKNOWN'in a and read(out)[1];b=subprocess.check_output(['python','parallel_frontier.py',out,out2,'--workers','2','--chunk','500','--seconds','30'],text=True);assert 'FOUND'in b,b
 print('interrupted/resumed output',('FOUND'in a)or('FOUND'in b))
print('Parallel frontier controls',count,'independent template comparisons,',split,'actually split')
