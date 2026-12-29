"""Global exact necessary signed-edge relaxation for *all* punctured projected codes."""
from itertools import product,combinations
from pathlib import Path
import sys,json
F=list(product(range(3),repeat=5));ix={w:i for i,w in enumerate(F)};D=[[sum(a!=b for a,b in zip(x,y)) for y in F] for x in F]
N=[{j for j in range(243) if D[i][j]==1} for i in range(243)]
E=sorted((i,j) for i in range(243) for j in N[i] if i<j);ei={q:k for k,q in enumerate(E)}
def e(a,b):return ei[tuple(sorted((a,b)))]
def sl(a,b):return e(a,b)
class Add:
 def __init__(self,n):self.n=n;self.C=[]
 def var(self):self.n+=1;return self.n
 def add(self,*a):self.C.append(a)
def append_model(path):
 f=Path(path);ss=f.read_text().splitlines();h=ss[0].split();C=Add(int(h[2]));A=[i+2 for i in range(243)];Z=[[C.var(),C.var()] for q in E]
 for k,(i,j) in enumerate(E):
  a,b=Z[k];C.add(-a,-b);C.add(-A[i],-A[j],a,b)
  for v in (a,b):C.add(-v,A[i]);C.add(-v,A[j])
 stats={'edge_activation':len(C.C)}
 # At most two edges of each slope at any vertex.
 for i in range(243):
  for q in combinations(sorted(N[i]),3):
   for s in (0,1):C.add(*[-Z[e(i,j)][s] for j in q])
 stats['slope_degree']=len(C.C)-stats['edge_activation']
 # Every full coordinate line is a triangle: if both endpoints selected all three edge slopes equal.
 tri=set()
 for a in range(243):
  for b in N[a]:
   for c in N[a]&N[b]:
    tri.add(tuple(sorted((a,b,c))))
 for a,b,c in tri:
  p,q,r=(e(a,b),e(b,c),e(a,c))
  for s in (0,1):
   C.add(-Z[p][s],-A[c],Z[q][s]);C.add(-Z[p][s],-A[c],Z[r][s])
 stats['triangle']=len(tri)
 # Three steps in same slope forces same deleted pair at endpoints, unless a repeat.
 paths=set()
 for a in range(243):
  for b in N[a]:
   for c in N[b]-{a}:
    for d in N[c]-{a,b}:
     if D[a][d]<=2:paths.add(tuple(sorted((e(a,b),e(b,c),e(c,d)))))
 for q in paths:
  for s in (0,1):C.add(*[-Z[k][s] for k in q])
 stats['path3']=len(paths)
 # Axis rectangle: slopes must alternate; conditional opposite slopes at each vertex.
 squares=set()
 for a,b in combinations(range(243),2):
  if D[a][b]==2:
   p=N[a]&N[b]
   assert len(p)==2
   squares.add(tuple(sorted({a,b}|p)))
 for q in squares:
  for a in q:
   b,c=sorted(N[a]&set(q));d=next(i for i in q if i not in (a,b,c))
   for s in (0,1):C.add(-Z[e(a,b)][s],-Z[e(a,c)][s],-A[d])
 stats['square']=len(squares)
 out=f.with_name(f.name.replace('-master','-edge-master'));out.write_text(f'p cnf {C.n} {int(h[3])+len(C.C)}\n'+'\n'.join(ss[1:]+[' '.join(map(str,q))+' 0' for q in C.C])+'\n')
 print(stats,'vars',C.n-int(h[2]),'clauses',len(C.C),'path',out,flush=True)
 json.dump(stats,open('/tmp/a373-projected-edge-slope-stats.json','w'))
if __name__=='__main__':append_model(sys.argv[1])
