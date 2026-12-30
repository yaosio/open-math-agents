"""Append only verified NEW mass57 and Astra-crossing envelope constraints
as a headerless CNF delta after the exact known low model. All original
variable IDs (especially pure Y) stay intact. New variables > master nv.
"""
import sys,json
from pathlib import Path
from itertools import product,combinations
from cnf_counter import CNF
from binary_count import ge,le
master=Path(sys.argv[1]);base=Path(sys.argv[2]);out=Path(sys.argv[3]);src=Path('append_hierarchical_moments_projection_fourier_mod36_exact7_b3_heavycomponents.py');args=sys.argv[:];sys.argv=[str(src),str(base),'/tmp/a373-puncture6-high-yvars.txt','unused','--all-root-degrees'];ns={};exec(compile(src.read_text().split('# Linear expressions [constant,B1,B2,B3,B4].')[0],str(src),'exec'),ns);sys.argv=args
prior=ns['C'];occ=ns['occ'];B=ns['B'];nv0,nc0=ns['nv'],ns['nc'];with_header=master.open();_,_,nv,nc=with_header.readline().split();nv,nc=int(nv),int(nc)
for _ in range(nc0):next(with_header)
for i,cl in enumerate(prior.C):assert with_header.readline().split()==list(map(str,cl))+['0'],i
with_header.close();C=CNF(nv)
import runpy
astra=runpy.run_path('../astra-handoff-20261230/proof/cuts.py')
ex=astra['add_cuts'](C,occ,weighted=True,published=True)
ge(C,B[3],4834)
P=list(product(range(3),repeat=3));hd=lambda a,b:sum(x!=y for x,y in zip(a,b));shapes=[]
for H in combinations(P,3):
 if not all(hd(a,b)==2 for a,b in combinations(H,2)):continue
 if sum(len(set(x))==1 for x in zip(*H))!=1:continue
 U=[p for p in P if all(hd(p,h)>=2 for h in H)];O=[p for p in P if p not in H and p not in U];assert len(U)==len(O)==12;shapes.append((H,O))
assert len(shapes)==54
for coords in combinations(range(7),3):
 for H,O in shapes:
  guard=[-occ[coords,h][6] for h in H];q=[-x for p in O for x in occ[coords,p][:2]];assert len(q)==24
  for j in range(24):C.add(*guard,*q[:j],*q[j+1:])
  C.add(*guard,-C.count(q,3))
print('Astra and mass57-only constraints',len(C.C)-1,flush=True)
# Rebind exact binary weighted sum helper to this new CNF.
wsum0=ns['wsum'];ns['C']=C
from types import FunctionType
wsum=FunctionType(wsum0.__code__,ns)
E={};old={};rr={}
for l in Path('../scratch-cache/astra-marginal-crossing-envelope.txt').read_text().splitlines():
 if l.startswith('R '):_,n,r,a,b=l.split();rr[int(n)]=(int(r),int(a),int(b))
 elif l.startswith('bound '):_,n,s,a,b=l.split();E[int(n),int(s)]=(int(a),int(b))
for l in Path('../scratch-cache/global-marginal-b3-envelope.txt').read_text().splitlines():
 if l.startswith('bound '):_,n,s,a,b=l.split();old[int(n),int(s)]=(5*int(a),5*int(b))
assert E.keys()==old.keys()
def expr(a,b):
 terms=[];c=0
 for w,bb in [(a,B[2]),(b,B[3])]:
  if w<0:c+=w*((1<<len(bb))-1)
  for j,v in enumerate(bb):
   if w:terms.append((v if w>0 else -v,abs(w)<<j))
 return wsum(terms),c
EX={s:expr(-5*s,9) for s in range(-3,7)}
def guarded(bits,c,k,flag,lower):
 start=len(C.C);v=k-c
 if lower:
  if v>(1<<len(bits))-1:C.add(-C.true)
  elif v>0:ge(C,bits,v)
 else:
  if v<0:C.add(-C.true)
  elif v<(1<<len(bits))-1:le(C,bits,v)
 for i in range(start,len(C.C)):C.C[i]=(-flag,)+C.C[i]
ng=0;nl=nu=0;prev={}
for l in Path('../scratch-cache/global-marginal-envelope54.txt').read_text().splitlines():
 if l.startswith('bound '):_,n,a,b=l.split();prev[int(n)]=(int(a),int(b))
for n,(r,l,h) in rr.items():
 flag=C.var();pattern=[v if n>>i&1 else -v for i,v in enumerate(B[1])]
 for v in pattern:C.add(-flag,v)
 C.add(flag,*[-v for v in pattern]);ng+=1
 if r>2:guarded(B[3],0,4830+r,flag,True)
 if n in prev:
  if l>prev[n][0]:guarded(B[2],0,l,flag,True)
  if h<prev[n][1]:guarded(B[2],0,h,flag,False)
 for s in range(-3,7):
  a,b=E[n,s];oa,ob=old[n,s];bits,c=EX[s]
  if a>oa:guarded(bits,c,a,flag,True);nl+=1
  if b<ob:guarded(bits,c,b,flag,False);nu+=1
print('verified joint cut counts',ng,nl,nu,'delta vars',C.n-nv,'clauses',len(C.C),flush=True)
assert nl==166 and nu==2858
# Generic clean/dirty 34 crossing restrictions and n35 no-low two-five.
def conj(L):
 z=C.var()
 for x in L:C.add(-z,x)
 C.add(z,*[-x for x in L]);return z
clean={};dirty={};axis=[];daxis=[]
for i in range(7):
 for a in range(3):
  U=[occ[T,y] for T in combinations(range(7),3) if i in T for y in product(range(3),repeat=3) if y[T.index(i)]==a];assert len(U)==135
  n=occ[(i,),(a,)];ok=conj([u[2] for u in U]+[-u[5] for u in U]);okd=conj([u[1] for u in U]+[-u[5] for u in U])
  marks=[u[4] for u in U];low=[-u[2] for u in U]
  t1=C.count(marks,1);t2=C.count(marks,2);t3=C.count(marks,3)
  l1=C.count(low,1);l2=C.count(low,2)
  clean[i,a]=conj([n[33],-n[34],ok,t1,-t2])
  dirty[i,a]=conj([n[33],-n[34],okd,t1,-t2,l1,-l2])
  C.add(-n[34],n[35],-ok,-t2,t3)
 axis.append(-conj([-clean[i,a] for a in range(3)]))
 daxis.append(-conj([-dirty[i,a] for a in range(3)]))
C.atmost(axis,3);C.atmost(daxis,1)
for T in combinations(range(7),3):
 for i in T:
  j,k=[h for h in T if h!=i]
  C.add(-daxis[i],-axis[j],-axis[k])
  for a in range(3):
   marks=[occ[T,y][4] for y in product(range(3),repeat=3) if y[T.index(i)]==a]
   C.add(-clean[i,a],-axis[j],-axis[k],*marks)
r4=C.var();n=len(C.C);le(C,B[3],4834)
for i in range(n,len(C.C)):C.C[i]=(-r4,)+C.C[i]
n=len(C.C);ge(C,B[3],4835)
for i in range(n,len(C.C)):C.C[i]=(r4,)+C.C[i]
C.add(-r4,-C.count(axis,3))
for T in combinations(range(7),3):
 for y in product(range(3),repeat=3):
  u=occ[T,y];C.add(-r4,u[2]);C.add(-r4,-u[5])
print('total delta',C.n-nv,len(C.C),'r4 flag',r4)
with out.open('w') as f:f.writelines(' '.join(map(str,c))+' 0\n' for c in C.C)
Path(str(out)+'.meta').write_text(json.dumps({'base_nv':nv,'base_nc':nc,'new_nv':C.n,'new_nc':len(C.C),'r4':r4,'lower':nl,'upper':nu}))
