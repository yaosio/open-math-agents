"""Pareto-minimal forbidden-list sizes preventing four-row suffix coloring."""
from cnf_counter import CNF
from itertools import product,permutations,combinations
from pathlib import Path
import subprocess,sys,json,time
S=list(product(range(3),repeat=2));ok=[[all(a!=b for a,b in zip(x,y)) for y in S] for x in S]
graphs=[[(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)],[(0,1),(1,2),(2,3),(3,0)],[(0,1),(0,2),(1,2),(0,3)]]
names=['path','star','square','paw']
for name,E in zip(names,graphs):
 C=CNF(0);F=[[C.var() for _ in range(9)] for i in range(4)]
 for a in permutations(range(9),4):
  if all(ok[a[i]][a[j]] for i,j in E):C.add(*[F[i][a[i]] for i in range(4)])
 G=[[C.count(r,j) for j in range(1,7)] for r in F]
 for r in G:C.add(-r[5])
 f=Path(f'/tmp/a373-list-{name}.cnf');C.dump(f);dummy=Path('/tmp/a373-projection2-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n');sl=Path(f'/tmp/a373-list-{name}.slots');sl.write_text(' '.join(str(x) for r in F for x in r)+'\n')
 p=subprocess.Popen(['/tmp/a373-incremental-phase',str(f),str(dummy),str(sl)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
 def run(A):
  p.stdin.write('MA 5 '+str(len(A))+' '+' '.join(map(str,A))+'\n');p.stdin.flush();rc,*v=map(int,p.stdout.readline().split());return rc,set(v)
 def caps(c):return [-G[i][k] for i,k in enumerate(c) if k<5]
 def counts(v):return [sum(x in v for x in r) for r in F]
 V=[];t=time.monotonic()
 while True:
  rc,v=run([])
  if rc!=10:print(name,'status',rc,'types',len(V),'seconds',time.monotonic()-t,flush=True);assert rc==20;break
  c=counts(v)
  for i in range(4):
   while c[i]>0:
    d=c[:];d[i]-=1;rc,w=run(caps(d))
    if rc!=10:assert rc==20;break
    v=w;c=counts(v)
  V.append(c);print(name,c,flush=True)
  q=[-G[i][x-1] for i,x in enumerate(c) if x]
  p.stdin.write('ADD 1\n'+' '.join(map(str,q))+' 0\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
 p.stdin.write('Q\n');p.stdin.flush();p.wait();json.dump(V,open(f'/tmp/a373-list-{name}-min.json','w'))
