"""Exact packed modular convolution closure for moduli 3^e. Unit groups are cyclic; nonunit products project to a smaller cyclic group before the same packed check."""
import json,sys,time,collections
from pathlib import Path
sys.set_int_max_str_digits(0)
p=Path('intcomplexity');m=int(sys.argv[1]);B=int(sys.argv[2]);D=json.load(open(p/f'periodic-{m}-{B}.json'));S=D['small'];C=D['C'];e=0;q=m
while q%3==0:q//=3;e+=1
assert q==1
w=64;stride=w+1;MASK=(1<<w)-1

def U(k):
 if k<B:return S[k]
 q,j=divmod(k-B,3);return [x*3**q for x in C[j]]
def pack(xs):
 z=0
 for x in reversed(xs):assert 0<=x<1<<w;z=(z<<stride)+x
 return z
def guards(n):return ((1<<(stride*n))-1)//((1<<stride)-1)<<w
def rot(y,r,n):
 r%=n;d=stride*r;return (y>>d)+((y&((1<<d)-1))<<(stride*(n-r)))
def check(X,Y,G):return (G+Y-X)&G==G
# Map residues to their 3-adic valuation and discrete exponent of 2.
groups=[[3**v*pow(2,j,3**(e-v)) for j in range(2*3**(e-v-1))] for v in range(e)];loc={r:(v,j) for v,g in enumerate(groups) for j,r in enumerate(g)};assert len(loc)==m-1;assert set(loc)==set(range(1,m))
for r,(v,j) in loc.items():
 for s,(u,k) in loc.items():
  t=v+u;assert r*s%m==(0 if t>=e else groups[t][(j+k)%len(groups[t])])
K=2*B+4;rows=[U(k) for k in range(K+1)];P=[pack(x) for x in rows];G=guards(m);pg=[guards(len(g)) for g in groups];UG=[[ [row[r] for r in g] for g in groups] for row in rows];packedgroups=[[pack(g) for g in row] for row in UG];mins=[[min(g) for g in row] for row in UG]
# If the target already scales by 3, a source residue dominated by the cost-3 row need not be checked in the finite base. Strong induction proves it from the smaller cost pair.
variants=[rows]
for d in range(1,(K-B)//3+1):
 V=[]
 for k,row in enumerate(rows):
  prev=variants[-1][k]
  if k>=3*d:V.append([0 if not a or x<=3**d*y else x for a,x,y in zip(prev,row,rows[k-3*d])])
  else:V.append(prev)
 variants.append(V)
groupsV=[[[[row[r] for r in g] for g in groups] for row in V] for V in variants];maxs=[[[max(g) for g in row] for row in GV] for GV in groupsV];P=[ [pack(x) for x in V] for V in variants];mask=[[pack([int(x>0) for x in z]) for z in V] for V in variants];proj={}
for h in range(len(variants)):
 for b in range(B+3):
  for u in range(e):
   z=groupsV[h][b][u]
   for t in range(u,e):
    n=len(groups[t]);v=[max(z[j::n]) for j in range(n)];proj[h,b,u,t]=(pack(v),max(v),v)
T=time.perf_counter();counts=collections.Counter();
for a in range(1,B+3):
 for b in range(a,B+3):
  k=a+b;h=max(0,(k-B)//3);A,Z,Y=variants[h][a],variants[h][b],rows[k];mn=min(Y);counts['pairs']+=1
  # First prune trivial complete addition blocks.
  if max(A)+max(Z)<=mn:counts['add_full_skip']+=1
  else:
   for r,x in enumerate(A):
    if not x:continue
    if x+max(Z)<=mn:counts['add_scalar_skip']+=1;continue
    counts['add_packed']+=1;assert check(P[h][b]+x*mask[h][b],rot(P[0][k],r,m),G)
  # Multiplication: zero residue and each valuation/exponent class.
  assert A[0]*max(Z)<=Y[0] and max(A)*Z[0]<=Y[0]
  counts['mul_zero_checks']+=2
  for v in range(e):
   for u in range(e):
    if a==b and v>u:continue
    t=u+v
    if t>=e:
     assert maxs[h][a][v]*maxs[h][b][u]<=Y[0];counts['mul_zero_checks']+=1;continue
    PA,mxa,Av=proj[h,a,v,t];PB,mxb,Bv=proj[h,b,u,t]
    if mxa*mxb<=mins[k][t]:counts['mul_full_skip']+=1;continue
    for j,x in enumerate(Av):
     if not x:continue
     if x*mxb<=mins[k][t]:counts['mul_scalar_skip']+=1;continue
     counts['mul_packed']+=1;assert check(x*PB,rot(packedgroups[k][t],j,len(groups[t])),pg[t])
print('m',m,'B',B,'counts',dict(counts),'full scalar inequalities',2*m*m*counts['pairs'],'packed checks',counts['add_packed']+counts['mul_packed'],'seconds',time.perf_counter()-T,flush=True)
