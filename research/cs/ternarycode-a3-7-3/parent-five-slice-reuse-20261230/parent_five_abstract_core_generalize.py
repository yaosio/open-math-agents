"""Generalize independently checked projected obstructions by deleting or
weakening edge constraints. Abstract E1 forces both ternary labels differ;
E2 forces at least one. A host graph homomorphism respecting E1 and E2
(to host distance1 or2 for E2) preserves inconsistency. No non-edge,
distinctness, coordinate-shape, or no-triples requirements.
"""
import sys,json,subprocess,itertools as I
from pathlib import Path
from cnf_counter import CNF
F=list(I.product(range(3),repeat=5))
cad,trim,src,out=sys.argv[1:5];root=Path('/tmp/a373-parent-five-abstract-generalize');root.mkdir(exist_ok=True)
path=root/'temp.cnf';proof=root/'temp.drat';log=root/'temp.log'
def build(n,E):
 C=CNF(0);Y=[[[C.var() for _ in range(3)] for _ in range(2)] for _ in range(n)]
 for y in Y:
  for row in y:
   C.add(*row)
   for a,b in I.combinations(row,2):C.add(-a,-b)
 edge=None
 for (i,j),k in E.items():
  if k==1:
   if edge is None:edge=(i,j)
   for c in range(2):
    for a in range(3):C.add(-Y[i][c][a],-Y[j][c][a])
  elif k==2:
   for a,b in I.product(range(3),repeat=2):C.add(-Y[i][0][a],-Y[j][0][a],-Y[i][1][b],-Y[j][1][b])
 if edge:
  i,j=edge
  for c in range(2):C.add(Y[i][c][0]);C.add(Y[j][c][1])
 else:
  for c in range(2):C.add(Y[0][c][0])
 return C
def sat(n,E,cert=False):
 C=build(n,E);C.dump(path);cmd=[cad,'-q','-t','2',str(path)]
 if cert:cmd.append(str(proof))
 with open(log,'w') as f:r=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT).returncode
 if cert and r==20:
  z=subprocess.run([trim,str(path),str(proof)],capture_output=True,text=True,timeout=30)
  assert 's VERIFIED' in z.stdout
 return r
A=json.load(open(src));ans=[]
for i,P in enumerate(A):
 n=len(P);E={(j,k):d for j,k in I.combinations(range(n),2) if (d:=sum(a!=b for a,b in zip(F[P[j]],F[P[k]])))<=2}
 assert sat(n,E)==20;old=len(E);old1=sum(x==1 for x in E.values())
 for e in list(E):
  Q=dict(E);del Q[e]
  if sat(n,Q)==20:E=Q
  elif E[e]==1:
   Q=dict(E);Q[e]=2
   if sat(n,Q)==20:E=Q
 assert sat(n,E,True)==20
 # Verify no isolated vertices, unless original core wasn't inclusion-minimal.
 used={i for e in E for i in e};order=sorted(used);R={v:i for i,v in enumerate(order)}
 L=[(k,R[a],R[b]) for (a,b),k in sorted(E.items())]
 assert sat(len(order),{(a,b):k for k,a,b in L},True)==20
 for source,ext in [(path,'.cnf'),(proof,'.drat')]:
  (root/(f'pattern{i}'+ext)).write_bytes(source.read_bytes())
 print('pattern',i,'vertices',n,'->',len(order),'edges',old,'->',len(L),'E1',old1,'->',sum(k==1 for k,a,b in L),flush=True)
 ans.append(dict(n=len(order),edges=L,geometry=[P[v] for v in order]))
json.dump(ans,open(out,'w'))
