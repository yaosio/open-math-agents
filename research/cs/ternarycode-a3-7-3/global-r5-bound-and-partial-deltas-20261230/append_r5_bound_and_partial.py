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
 src=Path('append_hierarchical_moments_projection_fourier_mod18_exact7_b3_mass57.py');start=1586983;r4=1575632;flags=['--low','--all-root-degrees','--projected-max-roots']
else:
 src=Path('append_hierarchical_moments_projection_fourier_mod36_exact7_b3_heavycomponents.py');start=1173953;r4=1173950;flags=['--all-root-degrees']
args=sys.argv[:];sys.argv=[str(src),str(base),f'/tmp/a373-puncture6-{kind}-yvars.txt','unused']+flags;ns={};exec(compile(src.read_text().split('# Linear expressions [constant,B1,B2,B3,B4].')[0],str(src),'exec'),ns);sys.argv=args
prior=ns['C'];occ=ns['occ'];B=ns['B'];nv0,nc0=ns['nv'],ns['nc']
with master.open() as f:
 _,_,nv,nc=f.readline().split();nv,nc=int(nv),int(nc)
 for _ in range(nc0):next(f)
 for i,cl in enumerate(prior.C):assert f.readline().split()==list(map(str,cl))+['0'],i
C=CNF(start);C.add(-r4)
r5=C.var();n=len(C.C);le(C,B[3],4835)
for i in range(n,len(C.C)):C.C[i]=(-r5,)+C.C[i]
n=len(C.C);ge(C,B[3],4836)
for i in range(n,len(C.C)):C.C[i]=(r5,)+C.C[i]
# R=5 exact (B3<=4835 plus R>=5): no size0/1 or6+ triple cells.
for T in combinations(range(7),3):
 for y in product(range(3),repeat=3):
  u=occ[T,y];C.add(-r5,u[1]);C.add(-r5,-u[5])
out.write_text(''.join(' '.join(map(str,c))+' 0\n' for c in C.C))
print('exact prefix',len(prior.C),'new vars',C.n-start,'new clauses',len(C.C),'R5 flag',r5)
Path(str(out)+'.meta').write_text(json.dumps({'base_nv':nv,'base_nc':nc,'start':start,'new_nv':C.n,'new_nc':len(C.C),'r5':r5}))
