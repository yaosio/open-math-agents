"""Exact R>=5 (R4 all excluded) + conditional R5 no6 or1 (three of seven patterns closed).
Scope selected prior high or low global master and exact variable mapping."""
import sys,json
from pathlib import Path
from itertools import combinations,product
from cnf_counter import CNF
from binary_count import ge,le
kind=sys.argv[1];assert kind in ('low','high')
master=Path(sys.argv[2]);base=Path(sys.argv[3]);out=Path(sys.argv[4])
if kind=='low':
 src=Path('append_hierarchical_moments_projection_fourier_mod18_exact7_b3_mass57.py');start=1586985;r4=1586985;flags=['--low','--all-root-degrees','--projected-max-roots']
else:
 src=Path('append_hierarchical_moments_projection_fourier_mod36_exact7_b3_heavycomponents.py');start=1173955;r4=1173955;flags=['--all-root-degrees']
args=sys.argv[:];sys.argv=[str(src),str(base),f'/tmp/a373-puncture6-{kind}-yvars.txt','unused']+flags;ns={};exec(compile(src.read_text().split('# Linear expressions [constant,B1,B2,B3,B4].')[0],str(src),'exec'),ns);sys.argv=args
prior=ns['C'];occ=ns['occ'];B=ns['B'];nv0,nc0=ns['nv'],ns['nc']
with master.open() as f:
 _,_,nv,nc=f.readline().split();nv,nc=int(nv),int(nc)
 for _ in range(nc0):next(f)
 for i,cl in enumerate(prior.C):assert f.readline().split()==list(map(str,cl))+['0'],i
C=CNF(start);r5=r4
sys.setrecursionlimit(10000)
def conj(L):
 z=C.var()
 for x in L:C.add(-z,x)
 C.add(z,*[-x for x in L]);return z
# Remaining exact R5 decompositions have either zero or one low2 cell.
C.add(-r5,-C.count([-occ[T,y][2] for T in combinations(range(7),3) for y in product(range(3),repeat=3)],2))
for i in range(7):
 for a in range(3):
  cells=[(T,y,occ[T,y]) for T in combinations(range(7),3) if i in T for y in product(range(3),repeat=3) if y[T.index(i)]==a]
  U=[u for T,y,u in cells];assert len(U)==135
  n=occ[(i,),(a,)];okd=conj([u[1] for u in U]+[-u[5] for u in U]);ok=conj([u[2] for u in U]+[-u[5] for u in U])
  high=[u[4] for u in U];low=[-u[2] for u in U]
  h1=C.count(high,1);h2=C.count(high,2);h3=C.count(high,3);h4=C.count(high,4)
  l1=C.count(low,1);l2=C.count(low,2);l3=C.count(low,3)
  # n34 with precisely one five+two lows, others3/4, absent.
  C.add(-n[33],n[34],-okd,-h1,h2,-l2,l3)
  # n35 with precisely two fives+one low, absent.
  C.add(-n[34],n[35],-okd,-h2,h3,-l1,l2)
  # Precisely three fives/no lows and overlapping marked pair supports:
  # unmarked root exists, so size<=36; exact n35/36 catalogues empty.
  for j in range(7):
   if j==i:continue
   sharing=C.count([u[4] for T,y,u in cells if j in T],2)
   C.add(-n[34],-ok,-h3,h4,-sharing)
out.write_text(''.join(' '.join(map(str,c))+' 0\n' for c in C.C))
print('exact prefix',len(prior.C),'new vars',C.n-start,'new clauses',len(C.C),'R5 flag',r5)
Path(str(out)+'.meta').write_text(json.dumps({'base_nv':nv,'base_nc':nc,'start':start,'new_nv':C.n,'new_nc':len(C.C),'r5':r5}))
