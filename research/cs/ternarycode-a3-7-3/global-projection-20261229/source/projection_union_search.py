"""Choose 100 from exact aligned union of projections, then freely assign two ternary suffixes."""
from projection2_exact_swap import *
from mixed_projection_extension import run
from projected_ball_prune import N,B
def build_union(P):
 n=len(P);C=CNF(0);X={i:C.var() for i in P};Y={i:[[C.var() for _ in range(3)] for _ in range(2)] for i in P}
 C.exact([-X[i] for i in P],n-100);E=[]
 for i in P:
  for row in Y[i]:
   C.add(-X[i],*row)
   for x in row:C.add(-x,X[i])
   for a,b in combinations(row,2):C.add(-a,-b)
 for i,j in combinations(P,2):
  d=sum(a!=b for a,b in zip(F[i],F[j]))
  if d==1:
   E.append((i,j))
   for c in range(2):
    for t in range(3):C.add(-Y[i][c][t],-Y[j][c][t])
  elif d==2:
   for a,b in product(range(3),repeat=2):C.add(-Y[i][0][a],-Y[j][0][a],-Y[i][1][b],-Y[j][1][b])
 Q=set(P)
 for c in range(243):
  nn=[X[j] for j in sorted(N[c]&Q)];bb=[X[j] for j in sorted(B[c]&Q)]
  if len(bb)>9:C.atmost(bb,9)
  if c in Q and len(nn)>4:C.add(-X[c],-C.count(nn,5))
 # Normalize first surviving disjoint edge if enough. Else normalize first occupied vertex.
 seen=set();ee=[]
 for i,j in E:
  if i in seen or j in seen:continue
  ee.append((i,j));seen|={i,j}
  if len(ee)==n-99:break
 if len(ee)==n-99:
  prev=[]
  for i,j in ee:
   g=C.var();C.add(-g,X[i]);C.add(-g,X[j]);C.add(g,-X[i],-X[j])
   for c in range(2):C.add(*prev,-g,Y[i][c][0]);C.add(*prev,-g,Y[j][c][1])
   prev.append(g)
 else:
  prev=[]
  for i in P[:n-99]:
   for c in range(2):C.add(*prev,-X[i],Y[i][c][0])
   prev.append(X[i])
 return C,X,Y
if __name__=='__main__':
 cad=sys.argv[1];trim=sys.argv[2];lim=int(sys.argv[3]);data=json.load(open('/tmp/a373-projection-union-align.json'));rs=[]
 for i,r in sorted(enumerate(data),key=lambda e:len(e[1]['union'])):
  P=r['union'];C,X,Y=build_union(P);f=Path(f'/tmp/a373-proj-union-{i}.cnf');C.dump(f);rc,ok,sec,o=run(f,cad,trim,lim)
  print(i,r['a'],r['b'],len(P),C.n,len(C.C),rc,ok,sec,flush=True)
  if rc==10:
   M={int(z) for l in o.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};A=[]
   for k in P:
    if X[k] not in M:continue
    s=tuple(next(t for t in range(3) if Y[k][j][t] in M) for j in range(2));A.append(F[k]+s)
   assert len(A)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(A,2))
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER verified',flush=True);sys.exit(0)
  rs.append(dict(i=i,sources=[r['a'],r['b']],size=len(P),status=rc,verified=ok,sec=sec));json.dump(rs,open('/tmp/a373-proj-union-manifest.json','w'),indent=2)
