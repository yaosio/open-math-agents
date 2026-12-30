"""Reuse four-coordinate cell occupancy all the way down to 3/2/1-coordinate
marginals, obtaining exact B_k=sum binom(cell occupancy,2) and full E3..E7.
Append Delsarte and new unconditional Fourier gap, plus optional low-degree
population conditions. Existing master variable IDs preserved.
"""
import sys,shutil
from itertools import product,combinations
from collections import defaultdict
from math import comb
from cnf_counter import CNF
from binary_count import full,xor2,and2,ge,le
base,yfile,out=sys.argv[1:4];low='--low' in sys.argv
with open(base) as f:_,_,nv,nc=f.readline().split()
nv,nc=int(nv),int(nc);C=CNF(nv);Y=[list(map(int,l.split())) for l in open(yfile)];assert len(Y)==729 and all(len(y)==3 for y in Y) and len({v for y in Y for v in y})==2187 and all(1<=v<=nv for y in Y for v in y);assert "--projected-max-roots" not in sys.argv or (low and "--all-root-degrees" in sys.argv);X=list(range(1,730));F=list(product(range(3),repeat=6))
def wsum(terms):
 # terms=(literal, positive integer weight), carry-save by bit position
 B=[[]]
 for x,w in terms:
  assert w>=0
  i=0
  while w:
   if i>=len(B):B.append([])
   if w&1:B[i].append(x)
   w>>=1;i+=1
 i=0
 while i<len(B):
  while len(B[i])>2:
   a,b,c=B[i][-3:];B[i][-3:]=[];s,z=full(C,a,b,c);B[i].append(s)
   if i+1==len(B):B.append([])
   B[i+1].append(z)
  i+=1
 out=[];carry=None
 for row in B:
  rr=list(row)+([carry] if carry is not None else [])
  if len(rr)==3:s,carry=full(C,*rr)
  elif len(rr)==2:s=xor2(C,*rr);carry=and2(C,*rr)
  elif len(rr)==1:s=rr[0];carry=None
  else:s=-C.true;carry=None
  out.append(s)
 if carry is not None:out.append(carry)
 return out
occ={};B={};terms=[]
for coords in combinations(range(7),4):
 group=defaultdict(list)
 if 6 not in coords:
  for i,p in enumerate(F):group[tuple(p[j] for j in coords)].append(X[i])
 else:
  for i,p in enumerate(F):
   for c in range(3):group[tuple(p[j] for j in coords if j!=6)+(c,)].append(Y[i][c])
 for key,q in group.items():
  u=[C.count(q,j) for j in range(1,4)];occ[coords,key]=u;terms.extend((v,k) for k,v in enumerate(u) if k)
B[4]=wsum(terms);print('B4 cells',len(occ),'new vars',C.n-nv,'clauses',len(C.C),flush=True)
# Exact hierarchy. Each projected cell splits into 3 disjoint finer cells.
for k in (3,2,1):
 terms=[];ncell=0;cap={3:9,2:18,1:38}[k]
 for coords in combinations(range(7),k):
  d=next(j for j in range(7) if j not in coords);cc=tuple(sorted(coords+(d,)));i=cc.index(d)
  for key in product(range(3),repeat=k):
   parts=[occ[cc,key[:i]+(v,)+key[i:]] for v in range(3)];u=C.merge_unary(C.merge_unary(parts[0],parts[1],cap),parts[2],cap);occ[coords,key]=u;ncell+=1;terms.extend((v,t) for t,v in enumerate(u) if t)
 B[k]=wsum(terms);print('B'+str(k),'cells',ncell,'new vars',C.n-nv,'clauses',len(C.C),flush=True)
# Linear expressions [constant,B1,B2,B3,B4].
E={3:[0,0,0,0,1],4:[0,0,0,1,-4],5:[0,0,1,-3,6],6:[0,1,-2,3,-4],7:[4950,-1,1,-1,1]}
def add(a,b):return [x+y for x,y in zip(a,b)]
def mul(k,a):return [k*x for x in a]
K=lambda k,d:sum((-1)**i*2**(k-i)*comb(d,i)*comb(7-d,k-i) for i in range(k+1))
S={}
for k in range(1,8):
 s=[99*K(k,0),0,0,0,0]
 for d in range(3,8):s=add(s,mul(2*K(k,d),E[d]))
 S[k]=s
cache={}
def expression(a):
 key=tuple(a)
 if key in cache:return cache[key]
 c=a[0];terms=[]
 for i,w in enumerate(a[1:],1):
  if w<0:c+=w*((1<<len(B[i]))-1)
  for j,v in enumerate(B[i]):
   if w:terms.append((v if w>0 else -v,abs(w)<<j))
 bits=wsum(terms);cache[key]=(bits,c);return bits,c
def lower(a,k,guard=None):
 bits,c=expression(a);start=len(C.C);bound=k-c
 if bound>(1<<len(bits))-1:C.add(-C.true)
 else:ge(C,bits,bound)
 if guard is not None:
  for j in range(start,len(C.C)):C.C[j]=(-guard,)+C.C[j]
def upper(a,k,guard=None):
 bits,c=expression(a);start=len(C.C);bound=k-c
 if bound<0:C.add(-C.true)
 else:le(C,bits,bound)
 if guard is not None:
  for j in range(start,len(C.C)):C.C[j]=(-guard,)+C.C[j]
for d in range(3,8):lower(E[d],0)
for d,l,h in ((4,1260,1752),(5,481,1411),(6,959,1770),(7,46,347)):lower(E[d],l);upper(E[d],h)
lower(E[3],775);upper(E[3],800 if low else 1136)
if low:
 for d,l,h in ((4,1549,1752),(5,801,1181),(6,1112,1468),(7,190,308)):lower(E[d],l);upper(E[d],h)
# Exact mixed moment bounds; select cuts not implied by the box + Delsarte.
import json
from pathlib import Path
for kind in (["all","low"] if low else ["all"]):
 for rec in json.loads(Path(f"../scratch-cache/hole-radial-joint-{kind}-selected.json").read_text()):
  q=rec["direction"];a=[sum(q[i]*E[i+3][j] for i in range(5)) for j in range(5)]
  lower(a,rec["bound"])
# Published N(0,6,3)<=38 and N(1,6,3)<=74: each coordinate
# symbol occurs 26..38 times. Sum of three square counts <=3416,
# >=3334, attained at (26,36,38) and (33,33,34).
for i in range(7):
 for v in range(3):C.add(occ[(i,), (v,)][25])
lower([0,1,0,0,0],11319);upper([0,1,0,0,0],11606)
# Exact 7-coordinate marginal-type multiset envelope based on
# N(2,5,3)<=54, single coordinate frequencies26..38, A3(5,3)<=18.
# Every actual code has one of the enumerated B1 values; corresponding
# B2 is between aggregated min/max over all possible 3x3 pair tables.
env={}
for line in Path("../scratch-cache/global-marginal-envelope54.txt").read_text().splitlines():
 if line.startswith("bound "):
  _,n,l,h=line.split();env[int(n)]=(int(l),int(h))
g1={}
for n in range(11319,11607):
 bits,c=expression([0,1,0,0,0]);assert c==0
 pattern=[v if n>>i&1 else -v for i,v in enumerate(bits)]
 if n not in env:C.add(*[-v for v in pattern]);continue
 z=C.var();g1[n]=z
 for v in pattern:C.add(-z,v)
 C.add(z,*[-v for v in pattern])
 l,h=env[n];lower([0,0,1,0,0],l,z);upper([0,0,1,0,0],h,z)
# B1-conditioned B3 envelope: exact aggregate refinement bounds
# 9*B3 - 5*slope*B2 between 5*lo and 5*hi, shared counters.
for line in Path("../scratch-cache/global-marginal-b3-envelope.txt").read_text().splitlines():
 if line.startswith("bound "):
  _,n,s,l,h=line.split();n,s,l,h=map(int,(n,s,l,h))
  a=[0,0,-5*s,9,0]
  lower(a,5*l,g1[n]);upper(a,5*h,g1[n])
# Exact global covariance charge: each ternary character's energy
# (norm^2-1)/3 is >= (2*q mod3), where q is centered variance.
# Compute actual Q from one/two-coordinate unary occupancy residues;
# share signed prefix linear forms across canonical conjugate characters.
zero=(C.true,-C.true,-C.true)
def residue(u):
 r=tuple(C.var() for _ in range(3));C.add(*r)
 for a,b in combinations(r,2):C.add(-a,-b)
 def at(t):return C.true if t==0 else -C.true if t>len(u) else u[t-1]
 for t in range(len(u)+1):C.add(-at(t),at(t+1),r[t%3])
 return r
def neg(a):return (a[0],a[2],a[1])
def scale(a,k):return zero if k%3==0 else a if k%3==1 else neg(a)
cov_cache={}
def op(a,b,mul=False):
 if not mul:
  if a==zero:return b
  if b==zero:return a
  if a==b:return neg(a)
 else:
  if a==zero or b==zero:return zero
 key=(mul,*sorted((a,b)))
 if key in cov_cache:return cov_cache[key]
 r=tuple(C.var() for _ in range(3))
 for u,v in combinations(r,2):C.add(-u,-v)
 for i in range(3):
  for j in range(3):C.add(-a[i],-b[j],r[(i*j if mul else i+j)%3])
 cov_cache[key]=r;return r
def summ(a):
 q=zero
 for r in a:q=op(q,r)
 return q
mu=[];Q={}
for i in range(7):
 a=residue(occ[(i,),(1,)]);b=residue(occ[(i,),(2,)])
 u=op(a,neg(b));mu.append(u);Q[i,i]=summ([a,b,neg(op(u,u,True))])
for i,j in combinations(range(7),2):
 a,b,c,d=[residue(occ[(i,j),v]) for v in ((1,1),(1,2),(2,1),(2,2))]
 Q[i,j]=summ([a,d,neg(b),neg(c),neg(op(mu[i],mu[j],True))])
charges=[[] for _ in range(8)];chargechars=[[] for _ in range(8)]
def walk(i,k,q,L,P):
 if i==7:
  if k:charges[k].append(q);chargechars[k].append(P)
  return
 walk(i+1,k,q,L,P+(0,))
 base=op(q,Q[i,i])
 for a in ((1,2) if k else (1,)):
  r=op(base,scale(L[i],-a))
  Z=L.copy()
  for j in range(i+1,7):Z[j]=op(L[j],scale(Q[i,j],a))
  walk(i+1,k+1,r,Z,P+(a,))
walk(0,0,zero,[zero]*7,())
assert [len(charges[k]) for k in range(1,8)]==[(2**(k-1))*comb(7,k) for k in range(1,8)]
# Fourier F4 parity: 7-axis ternary FFT on actual Boolean word variables.
# Input bit (x,0), field representation u+v*omega, omega^2=1+omega.
# Reuse identical XOR gates and simplify constants to preserve SAT size.
xxcache={}
def Xor(a,b):
 if a==b:return -C.true
 if a==-b:return C.true
 if a==C.true:return -b
 if b==C.true:return -a
 if a==-C.true:return b
 if b==-C.true:return a
 key=tuple(sorted((a,b)))
 if key not in xxcache:xxcache[key]=xor2(C,a,b)
 return xxcache[key]
# Modulo-four Eisenstein ring: each coefficient u+v omega has two
# binary digits per component. Shared two-bit modular arithmetic.
acache={}
def And(a,b):
 if a==b:return a
 if a==-b or a==-C.true or b==-C.true:return -C.true
 if a==C.true:return b
 if b==C.true:return a
 key=tuple(sorted((a,b)))
 if key not in acache:acache[key]=and2(C,a,b)
 return acache[key]
zero2=(-C.true,-C.true)
def add2(a,b):return Xor(a[0],b[0]),Xor(Xor(a[1],b[1]),And(a[0],b[0]))
def neg2(a):return a[0],Xor(a[1],a[0])
def mul2(a,b):return And(a[0],b[0]),Xor(And(a[0],b[1]),And(a[1],b[0]))
def plus(a,b):return add2(a[0],b[0]),add2(a[1],b[1])
def mulw(a):return neg2(a[1]),add2(a[0],neg2(a[1]))
def mulw2(a):return add2(a[1],neg2(a[0])),neg2(a[0])
V7=list(product(range(3),repeat=7))
H4={p+(c,):((Y[i][c],-C.true),zero2) for i,p in enumerate(F) for c in range(3)}
for j in range(7):
 for tail in product(range(3),repeat=6):
  p=[tail[:j]+(v,)+tail[j:] for v in range(3)]
  a,b,c=[H4[q] for q in p]
  H4[p[0]]=plus(plus(a,b),c)
  H4[p[1]]=plus(plus(a,mulw(b)),mulw2(c))
  H4[p[2]]=plus(plus(a,mulw2(b)),mulw(c))
# H(0)=100=0 mod4.
for u in H4[(0,)*7]:
 for v in u:C.add(-v)
canonical=[[] for _ in range(8)]
for p in V7:
 k=sum(bool(i) for i in p)
 if k and next(i for i in p if i)!=2:canonical[k].append(p)
assert canonical==chargechars
from fourier_mod9_marginal_cnf import make_mod9,lutrows,apply_lattice
mod9characters=make_mod9(C,occ,residue,op,summ,scale,canonical)
lattice_rows=lutrows("../scratch-cache/eisenstein-mod36-lattice-charge.log")
# Exact support-seven energy domains determined by nonnegative
# projection counts (n0+n1+n2=100) and the same residue classes.
energy_domain=[]
for line in Path("../scratch-cache/eisenstein-exact-energy-domains.log").read_text().splitlines():
 if line.startswith("bad 36 "):
  _,mod,_aa,_bb,_rr,_mm,_vv=line.split();energy_domain.append(tuple(map(int,(_aa,_bb,_rr,_mm,_vv))))
assert len(energy_domain)==17874


def mod9(bits,const):
 r=[C.true]+[-C.true]*8
 for i,v in enumerate(bits):
  step=pow(2,i,9);q=[C.var() for _ in range(9)]
  for j in range(9):
   C.add(v,-r[j],q[j]);C.add(-v,-r[j],q[(j+step)%9])
  C.add(*q)
  for a,b in combinations(q,2):C.add(-a,-b)
  r=q
 return [r[(j-const)%9] for j in range(9)]
for k in range(1,8):
 bits,const=expression(S[k]);terms=[(v,1<<i) for i,v in enumerate(bits)]
 sumF=zero2;rs=zero;charge_const=const;energyterms=[]
 for r,p in zip(charges[k],canonical[k]):
  a,b=H4[p]
  # norm = a^2-ab+b^2 mod4; its high bit h distinguishes
  # odd norm 1 from odd norm 3. Even norm must be 0 mod4.
  n=add2(add2((a[0],-C.true),(b[0],-C.true)),neg2(mul2(a,b)))
  z=-n[0];h=n[1];C.add(-z,-h)
  # F=(norm-1)/3 mod4 is 1 at norm0, 0 at norm1, 2 at norm3.
  sumF=add2(sumF,(z,h))
  # CRT of F mod3=2q and F mod4 gives exact minimum residue 0..11.
  # norm0 [9,5,1], norm1 [0,8,4], norm3 [6,2,10].
  nz1=And(-z,-h);nz3=h
  weights=[(r[1],12),(r[2],6),(And(z,r[0]),54),(And(z,r[1]),18),
           (And(-z,r[2]),18),(And(nz1,r[1]),36),(And(nz3,r[0]),36),(And(nz3,r[2]),36)]
  if k==7:
   # Fchar = CRT base +12*d. Actual d must be one of 7..15
   # possible energies per mod36 class. Prefix complement clauses
   # encode exactly that finite set conditional on actual residues.
   d=[C.var() for _ in range(9)];AA,BB=mod9characters[p]
   resbits=[a[0],a[1],b[0],b[1]]
   rconds=[[v if j>>i&1 else -v for i,v in enumerate(resbits)] for j in range(16)]
   for j,l,rid,m,v in energy_domain:
    cond=[AA[j],BB[l]]+rconds[rid]+[d[i] if v>>i&1 else -d[i] for i in range(9) if m>>i&1]
    C.add(*[-x for x in cond])
   energyterms.extend(weights+[(v,72<<i) for i,v in enumerate(d)])
  weights.extend(apply_lattice(C,k,*mod9characters[p],r,[a[0],a[1],b[0],b[1]],lattice_rows[k],4,72))
  terms.extend((-v,w) for v,w in weights);charge_const-=sum(w for _,w in weights)
  rs=op(rs,neg(r))
 z=wsum(terms);ge(C,z,-charge_const)
 if k==7:
  # S_7 equals the sum of actual energy candidates, not just their
  # minima. Complement positive weights to enforce exact equality.
  eq=wsum([(v,1<<i) for i,v in enumerate(bits)]+[(-v,w) for v,w in energyterms])
  target=sum(w for _,w in energyterms)-const
  ge(C,eq,target);le(C,eq,target)

 # Actual S=bits+const mod8 equals 6*sumF.
 carry=-C.true;S3=[]
 for i in range(3):
  v=bits[i];b=C.true if (const%8)>>i&1 else -C.true
  S3.append(Xor(Xor(v,b),carry))
  carry=And(v,b) if carry==-C.true else (-And(-v,-b) if carry==C.true else full(C,v,b,carry)[1])
 C.add(-S3[0])
 for u,v in [(S3[1],sumF[0]),(S3[2],Xor(sumF[0],sumF[1]))]:
  C.add(-u,v);C.add(u,-v)
 # Also S mod9=6*sum(2q mod3). rs is that sum modulo3.
 R9=mod9(bits,const)
 for q in range(3):C.add(-rs[q],R9[(6*q)%9])
print('mod4 Eisenstein FFT parity and mod9 covariance gates',len(xxcache),len(acache),flush=True)
# Universal F7 gap: if a nonzero centered even degree<=2 sign
# polynomial q on full support, at least 16 conjugate pairs charge>=1.
# If q identically0, normalized H≡1modλ³. Either nonzero cubic residual
# costs >=8*6=48, or H≡1modλ⁴ and each nonunit costs>=21.
flag7=C.var();upper(S[7],0,flag7);lower(S[7],96,-flag7)
gzero=C.var()
for r in charges[7]:C.add(-gzero,r[0])
C.add(gzero,*[-r[0] for r in charges[7]])
h=C.var();C.add(-gzero,flag7,h);lower(S[7],126,h)
print("actual covariance mod3 gates",len(cov_cache),"characters",sum(map(len,charges)),flush=True)
# Published mixed shortening bounds on actual local slice cells.
# (1,5,3)<=33: pair cell t >= each parent coordinate count -33.
# (1,4,3)<=12: triple cell t >= each parent pair count -12.
# (1,3,3)<=6: four-coordinate cell t >= each parent triple count -6.
# All constraints are direct implications between existing unary bits.
before=len(C.C)
for k,cap in ((2,33),(3,12),(4,6)):
 for coords in combinations(range(7),k):
  for key in product(range(3),repeat=k):
   u=occ[coords,key]
   for j in range(k):
    parent=occ[coords[:j]+coords[j+1:],key[:j]+key[j+1:]]
    for t in range(1,min(len(u),len(parent)-cap)+1):
     C.add(-parent[cap+t-1],u[t-1])
# (2,5,3)<=54: complement two symbol restrictions, pair cell
# t <= r+s-46, enforce via unary threshold implications.
def at(u,k):return C.true if k<=0 else -C.true if k>len(u) else u[k-1]
for coords in combinations(range(7),2):
 for key in product(range(3),repeat=2):
  u=occ[coords,key];r=occ[(coords[0],),(key[0],)];s=occ[(coords[1],),(key[1],)]
  for t in range(1,len(u)+1):
   for a in range(26,39):
    # if r<=a and t>=t then s>=46+t-a
    b=46+t-a
    if b<=26:continue
    C.add(at(r,a+1),-at(u,t),at(s,b))
# Exact 4D perfect completion lemma (all anchored cliques size7/8
# independently verified, perfect9 covers81). Two sibling ternary
# slices differ in one fixed coordinate; each omitted perfect ball
# admits at most one word in an adjacent sibling.
for coords in combinations(range(7),3):
 for key in product(range(3),repeat=3):
  u=occ[coords,key]
  for j in range(3):
   parent=occ[coords[:j]+coords[j+1:],key[:j]+key[j+1:]]
   for t in (7,8,9):C.add(-u[t-1],-parent[18-t])
   for v in range(3):
    if v==key[j]:continue
    sibling=occ[coords,key[:j]+(v,)+key[j+1:]]
    for t in (7,8,9):C.add(-u[t-1],-sibling[9-t])
# Exact 6-word 4D classification: if an adjacent sibling has >=5,
# every selected word in a 6-word cell has exactly one distance4
# partner. Use one guard per cell and one OR over 16 opposite words.
# For size7+ the sibling condition already impossible.
wordid={p+(v,):Y[i][v] for i,p in enumerate(F) for v in range(3)}
for coords in combinations(range(7),3):
 free=[j for j in range(7) if j not in coords]
 for key in product(range(3),repeat=3):
  u=occ[coords,key];z=C.var()
  for j in range(3):
   for v in range(3):
    if v!=key[j]:C.add(-u[5],-occ[coords,key[:j]+(v,)+key[j+1:]][4],z)
  for digits in product(range(3),repeat=4):
   w=[0]*7
   for j,v in zip(coords,key):w[j]=v
   for j,v in zip(free,digits):w[j]=v
   x=wordid[tuple(w)];q=[]
   for dd in product(*[tuple(v for v in range(3) if v!=d) for d in digits]):
    ww=w.copy()
    for j,v in zip(free,dd):ww[j]=v
    q.append(wordid[tuple(ww)])
   assert len(q)==16
   C.add(-z,-x,*q)
# Global heavy-prefix geometry (stronger and smaller than enumerating
# individual parity-plane shapes). In every 3-coordinate projection,
# heavy>=7 fibers form min-distance2 prefixes; exact pattern enumeration
# under plane<=4 plus covering bound forces at most4 globally.
b3lower_terms=[];balanced_flags=[]
P3=list(product(range(3),repeat=3));Ng=[[j for j,v in enumerate(P3) if sum(a!=b for a,b in zip(w,v))<=1] for w in P3]
# All 54 U12 heavy-three shapes share one common prefix coordinate.
# Exact covered-ring classification rules out all six offdiagonal
# cells simultaneously attaining occupancy2.
h3ring=[]
for H in combinations(range(27),3):
 if any(sum(a!=b for a,b in zip(P3[i],P3[j]))!=2 for i,j in combinations(H,2)):continue
 U=set(range(27))-set().union(*(set(Ng[i]) for i in H))
 if len(U)!=12:continue
 common=[k for k in range(3) if len({P3[i][k] for i in H})==1];assert len(common)==1
 k=common[0];R=[i for i in range(27) if P3[i][k]==P3[H[0]][k] and i not in H];assert len(R)==6 and not set(R)&U
 h3ring.append((H,R))
assert len(h3ring)==54
h3component56=[tuple(map(int,l.split()[1:])) for l in Path("../scratch-cache/heavy-component-universal-shapes.log").read_text().splitlines() if l.startswith("shape ")]
assert len(h3component56)==1296

for coords in combinations(range(7),3):
 h=[occ[coords,p][6] for p in P3];C.atmost(h,3);C.atmost([occ[coords,p][5] for p in P3],12)
 for H,R in h3ring:C.add(*[-h[i] for i in H],*[-occ[coords,P3[i]][1] for i in R])
 z=[C.var() for p in P3]
 for i,v in enumerate(z):
  for j in Ng[i]:C.add(-v,-h[j])
  C.add(v,*[h[j] for j in Ng[i]])
 excess=[occ[coords,p][j] for p in P3 for j in (7,8)]
 H1=C.count(h,1);H2=C.count(h,2);H3=C.count(h,3);H4=C.count(h,4);U7=C.count(z,7);U8=C.count(z,8);U9=C.count(z,9);U10=C.count(z,10);U11=C.count(z,11);U12=C.count(z,12);U13=C.count(z,13);U14=C.count(z,14)
 s6=[occ[coords,p][5] for p in P3];C.add(-C.count(h,1),-C.count(s6,12));C.add(-H3,U12,-C.count(s6,11))
 # Geometric/cover bounds: H=3 => uncovered>=8; H=4 => 7<=U<=8.
 C.add(-H3,H4,U12);C.add(-H3,H4,-U13);C.add(-H4,U8);C.add(-H4,-U9)
 ee=[C.count(excess,k) for k in range(1,8)]
 # H3 has U11 or U12. Exact local replay bounds total heavy excess
 # at one in U11 and two in U12; constrain actual uncovered mass.
 C.add(-H3,-ee[0])
 # Global aggregate B3 lower envelope: exact separable-convex minima
 # for each triple projection. Independent heavy and excess guards.
 b3lower_terms.extend([(H1,13),(H2,15),(H3,12),(ee[0],21),(ee[1],15),(ee[2],32),(ee[3],23)])
 b3lower_terms.append((and2(C,and2(C,H2,-H3),-U14),6))
 b3lower_terms.append((and2(C,H3,-U12),3))
 # Each projection of 100 words has B3-projection=138+sum (t-3)(t-4)/2.
 # Unbalanced H0 projections pay at least one additional pair.
 bal=C.var();balanced_flags.append(bal)
 for p in P3:
  u=occ[coords,p];C.add(-bal,u[2]);C.add(-bal,-u[4])
 C.add(bal,*[-occ[coords,p][2] for p in P3],*[occ[coords,p][4] for p in P3])
 b3lower_terms.append((and2(C,-H1,-bal),1))

 b3lower_terms.append((and2(C,and2(C,H1,-H2),ee[1]),13))

 um=wsum([(and2(C,z[i],occ[coords,p][k]),1) for i,p in enumerate(P3) for k in range(6)])
 def guarded_mass(f,n,*guards):
  start=len(C.C);f(C,um,n)
  for j in range(start,len(C.C)):C.C[j]=tuple(guards)+C.C[j]
 guarded_mass(ge,53,-H3,U12);guarded_mass(le,53,-H3,U12)
 guarded_mass(ge,56,-H3,-U12);guarded_mass(le,58,-H3,-U12)
 # H3 all7, O12 cap2: pair contribution >= 63+(79-m-12)
 # + convex minimum U cell pairs: 104,108,112 at m56,57,58.
 # Thus per-projection B3 >=178,181,184 (138+40/43/46).
 massflags={}
 for m in (57,58):
  flag=C.var();massflags[m]=flag
  guarded_mass(ge,m,-flag);guarded_mass(le,m-1,flag)
  b3lower_terms.append((and2(C,H3,flag),3))
 # These prefix-mask exclusions hold for every mass56 heavy start
 # after checking all three tail cases and all 24 prefix stabilizers.
 for a,b,c,*r in h3component56:C.add(-h[a],-h[b],-h[c],massflags[57],*[-occ[coords,P3[j]][5] for j in r])

 guarded_mass(ge,58,-H3,U12,-ee[0]);guarded_mass(ge,60,-H3,-U12,-ee[0])
 guarded_mass(ge,63,-H3,-U12,-ee[1])
 for p in P3:guarded_mass(ge,65,-H3,-U12,-occ[coords,p][8])

 # 100 <=54+5H+4U−sum excess. Since 54 excess bits,
 # 5H+4U+sum negated excess >=100 exactly.
 bits=wsum([(v,5) for v in h]+[(v,4) for v in z]+[(-v,1) for v in excess]);ge(C,bits,100)
 # At four heavy, U=7 permits at most2 excess, U=8 at most6.
 C.add(-H4,U8,-ee[2]);C.add(-H4,-U8,-ee[6])
 for p,v in zip(P3,z):
  u=occ[coords,p]
  C.add(-H4,U8,-v,u[3])
  C.add(-H4,U8,-v,-ee[0],u[4])
  C.add(-H4,U8,-v,-ee[1],u[5])
  for k in range(1,7):C.add(-H4,-U8,-v,-ee[k-1],u[k-1])
  # H=3, U=8: uncovered >=5 (>=6 if any excess).
  C.add(-H3,H4,U9,-v,u[4]);C.add(-H3,H4,U9,-v,-ee[0],u[5])
  # H=3, U=9: uncovered >=1+excess, excess<=5.
  C.add(-H3,H4,-U9,U10,-v,u[0])
  for k in range(1,6):C.add(-H3,H4,-U9,U10,-v,-ee[k-1],u[k])

# Sum the per-projection lower envelopes into one bound without
# introducing 35 individual wide B3 counters.
global_b3=wsum([(v,1<<i) for i,v in enumerate(B[3])]+[(-v,w) for v,w in b3lower_terms])
ge(C,global_b3,4830+sum(w for _,w in b3lower_terms))
print('global heavy/excess-dependent B3 lower terms',len(b3lower_terms),flush=True)
# When all35 projections balance, every triple deficit is an exact
# 8-point subset of F3^3. Pair marginal intervals refined jointly by
# all triple types: sum three pair moments across35 triples=5*B2.
allbal=C.count(balanced_flags,35)
allbalenv={}
for line in Path("../scratch-cache/balanced-triple-deficit-intersection.txt").read_text().splitlines():
 if line.startswith("bound "):
  _,n,l,h=line.split();allbalenv[int(n)]=(int(l),int(h))
for n,z in g1.items():
 if n not in allbalenv:C.add(-allbal,-z);continue
 guard=and2(C,allbal,z);l,h=allbalenv[n]
 lower([0,0,1,0,0],l,guard);upper([0,0,1,0,0],h,guard)
print('all-balanced exact triple-marginal cases',len(allbalenv),flush=True)
# Exact local deficit and root-distance identities in the all-balanced
# branch. The three selected normalization anchors are known present.
# Use direct signed literal sums with a guarded threshold.
def signed_root_bound(terms,constant,guard):
 pos=[];offset=constant
 for v,w in terms:
  if w<0:offset+=w;pos.append((-v,-w))
  elif w>0:pos.append((v,w))
 start=len(C.C);bits=wsum(pos);ge(C,bits,-offset)
 for j in range(start,len(C.C)):C.C[j]=(-guard,)+C.C[j]
for x in ((0,0,0,0,0,0,0),(1,1,0,0,0,0,1),(1,0,1,0,0,0,2)):
 ss=[(-v,1) for i in range(7) for v in occ[(i,),(x[i],)][:36]]
 pp=[(-v,1) for a in combinations(range(7),2) for v in occ[a,tuple(x[j] for j in a)][:12]]
 kk=[(-occ[a,tuple(x[j] for j in a)][3],1) for a in combinations(range(7),3)]
 dd=[(Y[i][v],1) for i,p in enumerate(F) for v in range(3) if sum(a!=b for a,b in zip(p+(v,),x))==3]
 def multerms(q,k):return [(v,w*k) for v,w in q]
 signed_root_bound(multerms(kk,-1)+multerms(dd,-4),105,allbal)
 signed_root_bound(multerms(pp,-1)+multerms(kk,3)+multerms(dd,6),-84,allbal)
 signed_root_bound(multerms(ss,-1)+multerms(pp,2)+multerms(kk,-3)+multerms(dd,-4),98,allbal)
 signed_root_bound(ss+multerms(pp,-1)+kk+dd,-20,allbal)
 # Disjoint radius-one balls in the 128-point opposite binary cube:
 # D6+4D7<=64, hence 3s-2p+k<=46; D7<=16.
 signed_root_bound(multerms(ss,-3)+multerms(pp,2)+multerms(kk,-1),46,allbal)
 signed_root_bound(multerms(ss,-1)+pp+multerms(kk,-1)+multerms(dd,-1),36,allbal)
print('allbalanced selected-root exact distance bounds',3,flush=True)
# All-balanced and minimum B2=10626 imply E3>=789 by the
# shared quartic Walsh/cut endpoint obstruction.
bits2,c2=expression([0,0,1,0,0]);assert c2==0
pattern=[v if (10626>>i)&1 else -v for i,v in enumerate(bits2)]
b2min=C.var()
for v in pattern:C.add(-b2min,v)
C.add(b2min,*[-v for v in pattern])
lower(E[3],790,and2(C,allbal,b2min))




# Adjacent tail fibers are pairwise disjoint. Exact rooted catalog
# gives at most 4/3/2 disjoint adjacent6 tail codes for center4/5/6.
# The forced three-set component of a size6 center with neighbors
# implies every simple size6 path of three edges has endpoints d3.
adj=[[j for j in N if j!=i] for i,N in enumerate(Ng)]
# Complete connected-component three-color obstruction catalog.
forbidden_paths=[tuple(map(int,l.split()[1:])) for l in Path("../scratch-cache/six-prefix-components.log").read_text().splitlines() if l.startswith("bad ")]
assert len(forbidden_paths)==2889
print('distinct forbidden full6 component sets',len(forbidden_paths),flush=True)
fivepath=[tuple(map(int,l.split()[1:])) for l in Path("../scratch-cache/five-prefix-path-verify.log").read_text().splitlines() if l.startswith('bad ')]
rings=[tuple(map(int,l.split()[1:])) for l in Path("../scratch-cache/six-prefix-ring-templates.log").read_text().splitlines() if l.startswith('bad ')]
assert len(fivepath)==3969 and len(rings)==2916
componentcaps=[tuple(map(int,l.split()[1:])) for l in Path("../scratch-cache/six-component-capacity-templates.log").read_text().splitlines() if l.startswith("cap ")]
assert len(componentcaps)==8424
componentpair=[tuple(map(int,l.split()[1:])) for l in Path("../scratch-cache/six-component-pair-templates.log").read_text().splitlines() if l.startswith("paircap ") and len(l.split())<=9]
assert len(componentpair)==17010

for coords in combinations(range(7),3):
 for i,p in enumerate(P3):
  u=occ[coords,p]
  s6=[occ[coords,P3[j]][5] for j in adj[i]]
  s5=[occ[coords,P3[j]][4] for j in adj[i]]
  for t in (4,5,6):C.add(-u[t-1],-C.count(s6,9-t))
  c2=C.count(s6,2);c3=C.count(s6,3);c4=C.count(s5,4)
  C.add(-u[5],-c4)
  C.add(-u[4],-C.count(s6,1),-C.count(s5,6))
  C.add(-u[5],-c2,-c4)
  C.add(-u[4],-c3,-c4)
 for path in forbidden_paths:C.add(*[-occ[coords,P3[j]][5] for j in path])
 for p,*rest in fivepath:C.add(-occ[coords,P3[p]][4],*[-occ[coords,P3[j]][5] for j in rest])
 for a,b,*rest in rings:C.add(-occ[coords,P3[a]][3],-occ[coords,P3[b]][3],*[-occ[coords,P3[j]][5] for j in rest])
 for p,b,*rest in componentcaps:C.add(-occ[coords,P3[p]][b],*[-occ[coords,P3[j]][5] for j in rest])
 for p,q,a,b,*rest in componentpair:C.add(-occ[coords,P3[p]][a-1],-occ[coords,P3[q]][b-1],*[-occ[coords,P3[j]][5] for j in rest])


# Pair-distance4 contribution of each triple-coordinate fiber:
# exact rooted 4D catalog (t=0..9): upper 0,0,1,3,2,2,3,0,0,0.
# Exact adjacent maximum by t and number of distance4 pairs gives
# a conditional lower bound from neighbors of size4/5/6.
D4upper=[];D4lower=[]
for coords in combinations(range(7),3):
 for i,p in enumerate(P3):
  u=occ[coords,p]
  D4upper.extend([(u[1],1),(u[2],2),(-u[3],1),(u[5],1),(-u[6],3)])
  nb4=C.count([occ[coords,P3[j]][3] for j in adj[i]],1)
  nb5=C.count([occ[coords,P3[j]][4] for j in adj[i]],1)
  nb6=C.count([occ[coords,P3[j]][5] for j in adj[i]],1)
  t4=and2(C,u[3],-u[4]);t5=and2(C,u[4],-u[5]);t6=and2(C,u[5],-u[6])
  D4lower.extend([(and2(C,t4,nb6),1),(and2(C,t5,nb5),1),(and2(C,t5,nb6),1),(and2(C,t6,nb4),2),(and2(C,t6,nb5),1)])
# E4 = B3 - 4*B4; sum upper has additive constant -4 per fiber.
upper4=wsum(D4upper+[(v,4<<i) for i,v in enumerate(B[4])]+[(-v,1<<i) for i,v in enumerate(B[3])])
ge(C,upper4,4*945+(1<<len(B[3]))-1)
lower4=wsum([(v,1<<i) for i,v in enumerate(B[3])]+[(-v,4<<i) for i,v in enumerate(B[4])]+[(-v,w) for v,w in D4lower])
ge(C,lower4,4*((1<<len(B[4]))-1)+sum(w for _,w in D4lower))
print('local-to-global E4 weighted terms',len(D4upper),len(D4lower),flush=True)

print("local shortening implications",len(C.C)-before,flush=True)
for k in range(1,8):lower(S[k],0)
lower(add(S[2],S[3]),180);lower([0,0,0,1,0],4830)
flag=C.var();upper(S[6],0,flag);lower(S[6],576,-flag)
print('full histogram + Fourier constraints extra vars',C.n-nv,'clauses',len(C.C),flush=True)
if low and '--all-root-degrees' in sys.argv:
 roots=[];coordslist=list(combinations(range(7),4))
 for i,p in enumerate(F):
  for c in range(3):
   w=p+(c,);q=[]
   for coords in coordslist:q.extend((v,1) for v in occ[coords,tuple(w[j] for j in coords)][1:])
   bits=wsum(q);start=len(C.C);le(C,bits,16)
   for j in range(start,len(C.C)):C.C[j]=(-Y[i][c],)+C.C[j]
   z=C.var();roots.append(z);C.add(-z,Y[i][c]);start=len(C.C);ge(C,bits,16)
   for j in range(start,len(C.C)):C.C[j]=(-z,)+C.C[j]
 ge(C,wsum([(z,1) for z in roots]),50)
 if '--projected-max-roots' in sys.argv:
  max7=[]
  for i,p in enumerate(F):
   q=[(X[j],1) for j,u in enumerate(F) if sum(a!=b for a,b in zip(p,u))==2];bits=wsum(q);z=C.var();max7.append(z);C.add(-z,*roots[3*i:3*i+3]);start=len(C.C);ge(C,bits,7);le(C,bits,7)
   for j in range(start,len(C.C)):C.C[j]=(-z,)+C.C[j]
  ge(C,wsum([(z,1) for z in max7]),43)
 print('shared local degree counts total extra vars',C.n-nv,'clauses',len(C.C),flush=True)
with open(base) as a,open(out,'w') as b:a.readline();b.write(f'p cnf {C.n} {nc+len(C.C)}\n');shutil.copyfileobj(a,b);b.writelines(' '.join(map(str,c))+' 0\n' for c in C.C)
print('wrote',out,C.n,nc+len(C.C),flush=True)
