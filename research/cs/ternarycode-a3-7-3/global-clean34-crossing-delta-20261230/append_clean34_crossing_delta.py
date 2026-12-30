"""Verified generic clean34 crossing consequences (all R), conditional R4
at most two clean axes, and exact no-35/two-five section condition.
Headerless delta on precise existing Astra+mass57 marginal model.
"""
import sys,json
from pathlib import Path
from itertools import product,combinations
from cnf_counter import CNF
from binary_count import le
master=Path(sys.argv[1]);base=Path(sys.argv[2]);out=Path(sys.argv[3]);start=int(sys.argv[4])
src=Path('append_hierarchical_moments_projection_fourier_mod18_exact7_b3_mass57.py')
args=sys.argv[:];sys.argv=[str(src),str(base),'/tmp/a373-puncture6-low-yvars.txt','unused','--low','--all-root-degrees','--projected-max-roots'];ns={};exec(compile(src.read_text().split('# Linear expressions [constant,B1,B2,B3,B4].')[0],str(src),'exec'),ns);sys.argv=args
prior=ns['C'];occ=ns['occ'];B=ns['B'];nv0,nc0=ns['nv'],ns['nc']
with master.open() as f:
 _,_,nv,nc=f.readline().split();nv,nc=int(nv),int(nc)
 for _ in range(nc0):next(f)
 for i,cl in enumerate(prior.C):assert f.readline().split()==list(map(str,cl))+['0'],i
assert start>=nv;C=CNF(start)
def conj(L):
 z=C.var()
 for x in L:C.add(-z,x)
 C.add(z,*[-x for x in L]);return z
clean={};axis=[]
for i in range(7):
 for a in range(3):
  U=[occ[T,y] for T in combinations(range(7),3) if i in T for y in product(range(3),repeat=3) if y[T.index(i)]==a];assert len(U)==135
  n=occ[(i,),(a,)];ok=conj([u[2] for u in U]+[-u[5] for u in U])
  marks=[u[4] for u in U];t1=C.count(marks,1);t2=C.count(marks,2);t3=C.count(marks,3)
  clean[i,a]=conj([n[33],-n[34],ok,t1,-t2])
  # Exact size35, both marked high pair cells5, all other3/4 impossible.
  C.add(-n[34],n[35],-ok,-t2,t3)
 axis.append(-conj([-clean[i,a] for a in range(3)]))
C.atmost(axis,3)
for T in combinations(range(7),3):
 for i in T:
  j,k=[h for h in T if h!=i]
  for a in range(3):
   marks=[occ[T,y][4] for y in product(range(3),repeat=3) if y[T.index(i)]==a]
   C.add(-clean[i,a],-axis[j],-axis[k],*marks)
# Universal R>=4 already proved in prior archive; exact prior flag R<=3.
C.add(-1542353)
# If R=4 (B3<=4834 given R>=4), all cost partitions admit <=2 clean axes.
# Implement implication B3<=4834 -> not >=3 clean axes by exact threshold.
r4=C.var();n=len(C.C);le(C,B[3],4834)
for i in range(n,len(C.C)):C.C[i]=(-r4,)+C.C[i]
from binary_count import ge
n=len(C.C);ge(C,B[3],4835)
for i in range(n,len(C.C)):C.C[i]=(r4,)+C.C[i]
C.add(-r4,-C.count(axis,3))
out.write_text(''.join(' '.join(map(str,c))+' 0\n' for c in C.C))
print('exact prefix',len(prior.C),'clauses; new',C.n-start,'vars',len(C.C),'clauses; r4 flag',r4)
Path(str(out)+'.meta').write_text(json.dumps({'base_nv':nv,'base_nc':nc,'start':start,'new_nv':C.n,'new_nc':len(C.C),'r4':r4,'clean_axis':axis}))
