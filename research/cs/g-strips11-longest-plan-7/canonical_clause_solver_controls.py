from itertools import product
from collections import deque
from pathlib import Path
import subprocess,random
r=random.Random(42)
root=Path('canonical-clause-small-controls');root.mkdir(exist_ok=True)
pos=neg=0
for it in range(120):
 n=3;N=8;raw=[];clauses=[]
 for e in range(6):
  a=sum(1<<p for p in range(6)if p!=e and r.random()<.5);raw.append(a)
  c=[]
  for _ in range(r.randrange(3)):
   q=a&r.randrange(64)
   if q:c.append(q)
  clauses.append(c)
 rows=[]
 for e,a in enumerate(raw):
  choices=[]
  for b in range(64):
   if b&~a or any(not(b&c)for c in clauses[e]):continue
   if b>>(e^1)&1:
    if b!=1<<(e^1):continue
   elif any(b>>(2*j)&3==3 for j in range(n)):continue
   choices.append(b)
  rows.append(choices)
 g=r.randrange(1,N);L=r.choice([a for a in range(1,8)if a%2==g.bit_count()%2])
 exists=False
 for a in product(*rows):
  d={0:0};q=deque([0])
  while q:
   u=q.popleft()
   true=sum(1<<(2*j+(u>>j&1))for j in range(n))
   for j in range(n):
    v=u^(1<<j);e=2*j+(v>>j&1)
    if a[e]&true and v not in d:d[v]=d[u]+1;q.append(v)
  if d.get(g,0)>=L:exists=True;break
 (root/'rules').write_text(''.join(f'{p} {e}\n'for e,a in enumerate(raw)for p in range(6)if a>>p&1))
 (root/'req').write_text(''.join(f'{e} {c}\n'for e,C in enumerate(clauses)for c in C))
 (root/'goal').write_text(str(g)+'\n')
 s=subprocess.run(['./edge_delete_canonical_clause',str(n),str(L),str(root/'rules'),str(g),'100000','0','','',str(root/'goal'),str(root/'req')],capture_output=True,text=True,timeout=5)
 got='FOUND 'in s.stdout
 # A raw available graph might not meet canonical clause syntax, but
 # every positive solver control should have a valid canonical witness.
 assert s.returncode==0 and got==exists,(it,exists,s.stdout,s.stderr,raw,clauses,g,L)
 assert got or 'PORTFOLIO DONE 1 unknown 0' in s.stdout or 'EXHAUSTED impossible' in s.stdout
 pos+=got;neg+=not got
print('120 clause-constrained canonical graph domains, independent exhaustive BFS; positives',pos,'negatives',neg,'PASS')
