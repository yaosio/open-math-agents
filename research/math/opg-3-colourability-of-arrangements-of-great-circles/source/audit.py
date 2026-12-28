"""Independent exact replay of graph builders, coordinate kernels, saved colorings and small cases."""
from pathlib import Path
from face_sweep import *
from midpoint import *
from partition import quotient,solve_partition
from kernel_probe import make_h
from pentagon_gadget import valid,obstruction
DATA=Path(__file__).resolve().parent.parent/'data'

def full_check(z,colors):
 P,E=signed_graph(z);assert len(colors)==2*len(P)
 # Direct independent edge tests, determinant recomputation uses no face code.
 for i,j,s in E:
  for p in (0,1):assert colors[2*i+p]!=colors[2*j+(p^s)]
 h,t=ht(colors);assert unht(h,t)==colors and compatible(h,t,E)
 return len(P),len(E)

def audit_graph(z):
 P,E=signed_graph(z);Q,H,arcs,F=face_data(z);R,J,a,G=swept_faces(z)
 assert P==Q==R and sorted(E)==H==J and arcs==a
 assert {x:sorted(y) for x,y in F.items()}=={x:sorted(y) for x,y in G.items()}
 # Faces' own directed-cycle check is in independent face_data.
 return P,E

def exact_small(z):
 P,E,A,F=swept_faces(z);H,T=triangle_rows(F,A);r,piv=rank(H);n=len(P);free=[i for i in range(n) if i not in piv];count=passes=good=0;mins=n
 for vals in I.product(range(3),repeat=len(free)-1):
  h=make_h(piv,n,free,[0]+list(vals));count+=1
  if collapses(h,E) is None:continue
  passes+=1;part=[h[u]!=h[v] for u,v,s in E];t,cut,m=quotient(n,E,part,True)
  if t is not None:
   good+=1;assert compatible(h,t,E);mins=min(mins,n-max(Counter(h).values()))
 return count,passes,good,mins
if __name__=='__main__':
 z=json.load(open(DATA/'published-26-normals.json'))['integer_normals'];audit_graph(z)
 for f in ['swap-26.json','full-26.json','flow-26-False.json','flow-26-True.json']:
  x=json.load(open(DATA/f));assert full_check(z,x['coloring'])==(325,650)
 print('Four independent valid 26-circle colorings verified.')
 print('Ternary midpoint kernel:',run(z,json.load(open(DATA/'full-26.json'))['coloring']))
 print('Binary edge-partition kernel:',edge_partition(z,json.load(open(DATA/'full-26.json'))['coloring']))
 for k in [5,6,7]:
  x=json.load(open(DATA/f'small-{k}-normals.json'));z=x['integer_normals'];audit_graph(z);full_check(z,x['full_coloring']);r=solve_partition(z);assert r['answer'];full_check(z,r['coloring']);print('mixed partition',k,r['iterations'],r['quotient_sizes'])
  if k<=6:print('exact h enumeration',k,exact_small(z))
 rng=random.Random(3851);total=0
 for k in range(3,31):
  for j in range(30):
   while True:
    z=[(rng.randrange(-10000,10001),rng.randrange(-10000,10001),1) for _ in range(k)]
    try:signed_graph(z);break
    except AssertionError:continue
   audit_graph(z);total+=1
 print('Exact graph, face and sweep builders agree on',total,'random arrangements.')
 W=[w for w in I.product(range(3),repeat=6) if valid(w)];assert len(W)==30 and all(obstruction(w) for w in W);print('30/30 six-port pentagon boundary words obstructed.')
