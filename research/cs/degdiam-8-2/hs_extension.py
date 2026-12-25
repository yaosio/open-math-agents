"""Exact fixed-new-graph extension of the 50-vertex Hoffman-Singleton graph.
Preserve all original edges and attach each original vertex to one new one.
The new graph must itself have diameter2 (disjoint old attachment classes).
"""
import itertools,time,sys,json
from pathlib import Path
from pysat.formula import CNF,IDPool
from pysat.card import CardEnc,EncType
from pysat.solvers import Solver
V=list(itertools.product(range(2),range(5),range(5)));idx={v:i for i,v in enumerate(V)}
A=[{idx[(a,i,(j+t*(1+a))%5)]for t in(-1,1)}|{idx[(1-a,l,(j+(-1)**a*i*l)%5)]for l in range(5)}for a,i,j in V]
assert all(len(x)==7 for x in A)and all(u in A[v]for u in range(50)for v in A[u])
assert all(v in A[u]or A[u]&A[v]for u,v in itertools.combinations(range(50),2))
if len(sys.argv)>1 and sys.argv[1].endswith('.json'):
 specs=json.load(open(sys.argv[1]))
else:
 PATS=[[(1,2),(2,3),(3,4)],[(1,2),(1,3),(1,4)],[(1,2),(2,3),(1,3)],[(1,2),(2,3),(4,5)],[(1,2),(3,4),(5,6)]]
 specs=[{'m':9,'name':'star9-'+str(i),'edges':[(0,j)for j in range(1,9)]+pat}for i,pat in enumerate(PATS)]
for sp in specs:
 m=sp['m'];N=[set()for _ in range(m)]
 for u,v in sp['edges']:N[u].add(v);N[v].add(u)
 sizes=[8-len(x)for x in N]
 assert sum(sizes)==50 and min(sizes)>=0 and all(v in N[u]or N[u]&N[v]for u,v in itertools.combinations(range(m),2))
 colors=[i for i in range(m)if sizes[i]]
 P=IDPool();F=CNF();x={(u,c):P.id(('assign',u,c))for u in range(50)for c in colors}
 for u in range(50):
  F.extend(CardEnc.equals([x[u,c]for c in colors],bound=1,vpool=P,encoding=EncType.seqcounter))
  for c in range(m):
   L=[x[u,j]for j in (N[c]|{c})if j in colors]
   if c in colors:L.extend(x[v,c]for v in A[u])
   F.append(L)
 for c in colors:F.extend(CardEnc.equals([x[u,c]for u in range(50)],bound=sizes[c],vpool=P,encoding=EncType.seqcounter))
 # HS is vertex-transitive, so choose old vertex 0 in any nonempty class.
 F.append([x[0,colors[0]]])
 t=time.monotonic();print(sp['name'],'sizes',sizes,'vars',F.nv,'clauses',len(F.clauses),flush=True)
 with Solver(name='cadical195',bootstrap_with=F)as s:
  s.conf_budget(200000);r=s.solve_limited();print('RESULT',sp['name'],r,'seconds',time.monotonic()-t,flush=True)
  if r is True:
   M=set(i for i in s.get_model()if i>0);color={u:next(c for c in colors if x[u,c]in M)for u in range(50)}
   E={(u,v)for u in range(50)for v in A[u]if u<v}|{tuple(sorted((50+u,50+v)))for u,v in sp['edges']}|{(u,50+c)for u,c in color.items()}
   B=[set()for _ in range(50+m)]
   for u,v in E:B[u].add(v);B[v].add(u)
   assert all(len(x)==8 for x in B) and all(v in B[u]or B[u]&B[v]for u,v in itertools.combinations(range(50+m),2))
   Path('answer-hs-'+sp['name']+'.txt').write_text(f'{50+m} {len(E)}\n'+''.join(f'{u} {v}\n'for u,v in sorted(E)));print('FOUND',flush=True);break
