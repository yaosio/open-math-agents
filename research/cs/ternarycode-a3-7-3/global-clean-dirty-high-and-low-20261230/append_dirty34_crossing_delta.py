"""Verified generic dirty34 crossing consequences and surviving R4 decomposition.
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
# Prior exact clean-axis literals from the verified global clean34 delta.
axis=[-1568344,-1569551,-1570763,-1571976,-1573189,-1574402,-1575615]
r4=1575632
assert start==1575635
dirty={};daxis=[]
for i in range(7):
 for a in range(3):
  U=[occ[T,y] for T in combinations(range(7),3) if i in T for y in product(range(3),repeat=3) if y[T.index(i)]==a];assert len(U)==135
  n=occ[(i,),(a,)];ok=conj([u[1] for u in U]+[-u[5] for u in U])
  marks=[u[4] for u in U];low=[-u[2] for u in U]
  high1=C.count(marks,1);high2=C.count(marks,2);low1=C.count(low,1);low2=C.count(low,2)
  dirty[i,a]=conj([n[33],-n[34],ok,high1,-high2,low1,-low2])
 daxis.append(-conj([-dirty[i,a] for a in range(3)]))
C.atmost(daxis,1)
for i in range(7):
 for j,k in combinations([j for j in range(7) if j!=i],2):
  # No triple of distinct section axes with one dirty plus two clean.
  C.add(-daxis[i],-axis[j],-axis[k])
# In R4 the only surviving excess decomposition is four size5 cells:
# no cell below3 or above5. Clauses apply only when R4 flag true.
for T in combinations(range(7),3):
 for y in product(range(3),repeat=3):
  u=occ[T,y];C.add(-r4,u[2]);C.add(-r4,-u[5])
out.write_text(''.join(' '.join(map(str,c))+' 0\n' for c in C.C))
print('exact prefix',len(prior.C),'clauses; new',C.n-start,'vars',len(C.C),'clauses; r4 flag',r4)
Path(str(out)+'.meta').write_text(json.dumps({'base_nv':nv,'base_nc':nc,'start':start,'new_nv':C.n,'new_nc':len(C.C),'r4':r4,'clean_axis':axis,'dirty_axis':daxis}))
