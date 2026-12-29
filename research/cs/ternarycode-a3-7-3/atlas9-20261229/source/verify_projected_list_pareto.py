"""Independent final DRAT proof that any four-row list failure dominates a recorded count vector."""
from cnf_counter import CNF
from itertools import product,permutations
from pathlib import Path
import subprocess,sys,json
S=list(product(range(3),repeat=2));ok=[[all(a!=b for a,b in zip(x,y)) for y in S] for x in S]
graphs=[[(0,1),(1,2),(2,3)],[(0,1),(0,2),(0,3)],[(0,1),(1,2),(2,3),(3,0)],[(0,1),(0,2),(1,2),(0,3)]]
for name,E in zip(['path','star','square','paw'],graphs):
 C=CNF(0);F=[[C.var() for _ in range(9)] for i in range(4)];nv=0
 for a in permutations(range(9),4):
  if all(ok[a[i]][a[j]] for i,j in E):C.add(*[F[i][a[i]] for i in range(4)]);nv+=1
 G=[[C.count(r,j) for j in range(1,7)] for r in F]
 for r in G:C.add(-r[5])
 L=json.load(open(f'/tmp/a373-list-{name}-min.json'))
 for c in L:C.add(*[-G[i][k-1] for i,k in enumerate(c) if k])
 f=Path(f'/tmp/a373-list-{name}-complete.cnf');C.dump(f);p=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify')
 with o.open('w') as out:rc=subprocess.run([sys.argv[1],'-q','-t','20',str(f),str(p)],stdout=out).returncode
 assert rc==20
 with v.open('w') as out:subprocess.run([sys.argv[2],str(f),str(p)],stdout=out,stderr=subprocess.STDOUT)
 assert 's VERIFIED' in v.read_text()
 print(name,'assignments',nv,'count patterns',len(L),'DRAT VERIFIED',flush=True)
