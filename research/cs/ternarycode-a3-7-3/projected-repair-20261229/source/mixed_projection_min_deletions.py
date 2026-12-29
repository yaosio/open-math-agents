"""Minimum deletions needed before a mixed-code projected set permits two ternary colors."""
from fixed_projected_coloring import *
from mixed_projection_extension import run
def build_optional(W,k):
 C=CNF(0);X=[C.var() for _ in W];Y=[[[C.var() for _ in range(3)] for _ in range(2)] for w in W];edges=[]
 C.exact([-x for x in X],k)
 for i,y in enumerate(Y):
  for row in y:
   C.add(-X[i],*row)
   for z in row:C.add(-z,X[i])
   for a,b in itertools.combinations(row,2):C.add(-a,-b)
 for i,j in itertools.combinations(range(len(W)),2):
  d=sum(a!=b for a,b in zip(W[i],W[j]))
  if d==1:
   edges.append((i,j))
   for c in range(2):
    for t in range(3):C.add(-Y[i][c][t],-Y[j][c][t])
  elif d==2:
   for a,b in itertools.product(range(3),repeat=2):C.add(-Y[i][0][a],-Y[j][0][a],-Y[i][1][b],-Y[j][1][b])
 ee=[];seen=set()
 for i,j in edges:
  if i in seen or j in seen:continue
  ee.append((i,j));seen|={i,j}
  if len(ee)==k+1:break
 if len(ee)==k+1:
  prev=[]
  for i,j in ee:
   g=C.var();C.add(-g,X[i]);C.add(-g,X[j]);C.add(g,-X[i],-X[j])
   for c in range(2):C.add(*prev,-g,Y[i][c][0]);C.add(*prev,-g,Y[j][c][1])
   prev.append(g)
 return C,X,Y
if __name__=='__main__':
 cad=sys.argv[1];trim=sys.argv[2];lim=int(sys.argv[3]);k=int(sys.argv[4]);G=json.load(open('/tmp/a373-mixed-proj-isometry.json'));lines=open('/tmp/a373-cameron-examples100.txt').read().splitlines();rs=[]
 for g in G:
  i=g[0];W=sorted({tuple(map(int,w[3:])) for w in lines[i].split()});C,X,Y=build_optional(W,k);f=Path(f'/tmp/a373-mixed-proj-{i}-delete{k}.cnf');C.dump(f);rc,ok,sec,o=run(f,cad,trim,lim)
  ds=[]
  if rc==10:
   vals={int(z) for l in o.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};ds=[j for j,x in enumerate(X) if x not in vals]
   assert len(ds)==k
   A=[]
   for j,w in enumerate(W):
    if j in ds:continue
    s=tuple(next(t for t,z in enumerate(row) if z in vals) for row in Y[j]);A.append(w+s)
   assert all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in itertools.combinations(A,2))
  rs.append(dict(seed=i,group=g,k=k,status=rc,verified=ok,sec=sec,deleted=ds))
  print(i,k,rc,ok,round(sec,4),ds,flush=True);json.dump(rs,open(f'/tmp/a373-mixed-proj-delete{k}-manifest.json','w'),indent=2)
