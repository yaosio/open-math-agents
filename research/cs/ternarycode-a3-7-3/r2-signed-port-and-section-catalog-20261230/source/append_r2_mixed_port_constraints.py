"""Exact signed-support port constraints and published mixed shortening caps
plus type-pair outside≤15 certified by exact rational dual. Adds no assumptions.
"""
from itertools import product,combinations
from pathlib import Path
from cnf_counter import CNF
from binary_count import binsum,le
from fractions import Fraction as F
import json,math,shutil
b=Path('/tmp/a373-astra-r2-normalized-anchored.cnf');meta=json.loads(Path(str(b)+'.meta').read_text());r=Path('../scratch-cache/astra-r2-anchored-combined-rup.cnf');out=Path('/tmp/a373-astra-r2-normalized-anchored-ports.cnf');f=b.open();_,_,nv,nc=f.readline().split();nv,nc=int(nv),int(nc);C=CNF(nv)
W={int(i):tuple(map(int,w)) for i,w in map(str.split,Path('/tmp/a373-astra-r2-normalized.words').read_text().splitlines())};assert len(W)==2187
X={m:[v for v,w in W.items() if sum((w[i]!=0)<<i for i in range(6))==m] for m in range(64)};cap=[1,1,2,3,6,8,16];U={}
for m,x in X.items():
 k=cap[m.bit_count()];C.atmost(x,k);U[m]=[C.count(x,j) for j in range(1,k+1)]
# Exact support-specific port resource. All sets disjoint by distance>=3.
for m in range(64):
 k=m.bit_count();q=U[m]*(k+3)
 for i in range(6):q+=U[m|(1<<i)] if not m>>i&1 else U[m^(1<<i)]*2
 le(C,binsum(C,q),3*2**k)
# Aggregate support inequalities (valid but the exact support inequalities
# frequently dominate them; include only if cap can actually bind).
for S in range(64):
 k=S.bit_count();r0=6-k
 if r0==0:continue
 for j in range(1,r0+1):
  q=[]
  for m in range(64):
   if m&S!=S:continue
   t=m.bit_count()-k;w=j if t==j else j+2 if t==j-1 else 2*(r0-j+2) if j>=2 and t==j-2 else 0
   if w:q+=U[m]*w
  cap0=3*2**(k+j-1)*math.comb(r0,j-1)
  if len(q)>cap0:le(C,binsum(C,q),cap0)
# All published mixed code bounds for restrictions to 6 coordinates.
N={0:[1,1,3,9,18,38,111],1:[1,2,6,12,33,74],2:[2,4,9,22,54],3:[3,6,18,42],4:[6,12,28],5:[8,22],6:[16]}
for I in range(1,64):
 k=I.bit_count();t=7-k;S=I
 while True:
  b0=S.bit_count();bound=N[b0][t-1];q=[x for m in range(64) if m&I==S for x in U[m]]
  if len(q)>bound:le(C,binsum(C,q),bound)
  if S==0:break
  S=(S-1)&I
# Strong exact type-specific LP caps; independently verify whole rational dual from serialized certificate.
D=json.loads(Path('/tmp/a373-astra-r2-binary-zero-mixed-port-lp-duals.json').read_text());A=D['A'];rhs=D['rhs'];E=D['E'];M=D['D'];count=0;out16=U[63][15];z=meta['types']
for q in D['certs']:
 i,j=q['i'],q['j'];y=[(k,F(s)) for k,s in q['y']];v=[(k,F(s)) for k,s in q['z']];assert all(a>=0 for k,a in y)
 # Objective index0 is all nonzero (binary zero-indicator pattern000000).
 for k in range(64):assert sum(a*A[t][k] for t,a in y)+sum(a*E[t][k] for t,a in v)>=int(k==0)
 bound=sum(a*rhs[t] for t,a in y)+sum(a*(M[i]+M[j])[t] for t,a in v);assert bound==F(q['ub']) and bound<17
 if bound<16:C.add(-z[0][i],-z[1][j],-out16);count+=1
assert count==28
r=Path('../scratch-cache/astra-r2-anchored-combined-rup.cnf');rd=r.read_text();n=len(rd.splitlines());g=out.open('w');g.write(f'p cnf {C.n} {nc+n+len(C.C)}\n');shutil.copyfileobj(f,g);g.write(rd);g.writelines(' '.join(map(str,c))+' 0\n' for c in C.C);g.close();f.close();print('R2 port model',C.n,nc+n+len(C.C),'new clauses',len(C.C),'cap15',count,flush=True)
