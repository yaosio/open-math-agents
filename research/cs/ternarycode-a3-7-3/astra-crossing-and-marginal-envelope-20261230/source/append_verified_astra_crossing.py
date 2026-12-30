"""Append Astra's verified crossing constraints after existing allocations.
Recreate deterministic occupancy prefix and check literal clause equality.
Use --published only after proof replay for T2/T3 and classification audit.
"""
import sys,shutil,runpy
from pathlib import Path
from cnf_counter import CNF
from binary_count import ge,le,and2
from itertools import combinations,product
src=Path('append_hierarchical_moments_projection_fourier_mod18_exact7_b3_mass57.py');base=Path(sys.argv[1]);old=Path(sys.argv[2]);out=Path(sys.argv[3]);published='--published' in sys.argv
argv=sys.argv[:];sys.argv=[str(src),str(base),'/tmp/a373-puncture6-low-yvars.txt','unused','--low','--all-root-degrees','--projected-max-roots'];ns={};prefix=src.read_text().split('# Linear expressions [constant,B1,B2,B3,B4].')[0];exec(compile(prefix,str(src),'exec'),ns);sys.argv=argv
prior=ns['C'];occ=ns['occ'];B=ns['B'];nv0,nc0=ns['nv'],ns['nc'];assert len(occ)==945+2835+189+21
with old.open() as f:
 _,_,nv,nc=f.readline().split();nv,nc=int(nv),int(nc);assert nv>=prior.n and nc>=nc0+len(prior.C)
 for _ in range(nc0):next(f)
 for i,cl in enumerate(prior.C):assert f.readline().split()==list(map(str,cl))+['0'],i
print('exact occupancy prefix matched',len(prior.C),'clauses and',prior.n,'variables',flush=True)
C=CNF(nv);astra=runpy.run_path('../astra-handoff-20261230/proof/cuts.py');ex=astra['add_cuts'](C,occ,weighted=True,published=published);ge(C,B[3],4832)
# If R=B3-4830<=3, six axes must be covered by ≥5 cells, hence no cell≥6
# (it alone contributes3, plus another distinct five needed). Also no cell≤1;
# it contributes≥3 leaving no high-weight cell for coverage. R=2 forces
# exactly two size5 cells on disjoint triples and all other cells size3/4.
def threshold(bits,k):
 z=C.var();n=len(C.C);le(C,bits,k)
 for i in range(n,len(C.C)):C.C[i]=(-z,)+C.C[i]
 n=len(C.C);ge(C,bits,k+1)
 for i in range(n,len(C.C)):C.C[i]=(z,)+C.C[i]
 return z
r2=threshold(B[3],4832);r3=threshold(B[3],4833)
for T in combinations(range(7),3):
 for y in product(range(3),repeat=3):
  u=occ[T,y];C.add(-r3,-u[5]);C.add(-r3,u[1]);C.add(-r2,u[2])
for i in range(7):
 a=[occ[T,y][4] for T in combinations(range(7),3) if i in T for y in product(range(3),repeat=3)];C.add(-r2,-C.count(a,2))
print('Astra cuts',C.n-nv,'vars',len(C.C),'clauses','published',published,'R2',r2,'R3',r3,flush=True)
Path(str(out)+'.meta').write_text(__import__('json').dumps({'r2':r2,'r3':r3,'exception':ex,'published':published}))
with old.open() as a,out.open('w') as b:a.readline();b.write(f'p cnf {C.n} {nc+len(C.C)}\n');shutil.copyfileobj(a,b);b.writelines(' '.join(map(str,c))+' 0\n' for c in C.C)
print('wrote',out,C.n,nc+len(C.C),flush=True)
