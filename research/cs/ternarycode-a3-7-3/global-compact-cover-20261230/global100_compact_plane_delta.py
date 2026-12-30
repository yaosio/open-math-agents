"""Exact R_T upper bounds conditioned on maximal fiber and marginals.
Plane-envelope values independently enumerated in C++ and transposed JS.
Use shared lookup for 7 axes ×5 local maxima, then compare each R_T.
"""
import sys,json,itertools
from cnf_counter import CNF
from binary_count import full,xor2,and2,le
d=json.load(open(sys.argv[1]));prior=json.load(open(sys.argv[2]));C=CNF(prior['nv']);O={(tuple(T),tuple(y)):u for T,y,u in d['occ']};RT={tuple(T):u for T,u in d['RT']}
E={4:[13,12,12,9,7,6,6,3,1,0,0,0,0],
5:[26,24,23,23,24,21,19,18,18,19,16,14,13],
6:[37,36,36,37,34,32,31,31,32,29,27,26,26],
7:[42,40,39,38,35,33,31,31,32,29,27,26,26],
8:[60,57,54,51,48,39,36,33,32,29,27,26,26]}
maxima={4:12,5:62,6:95,7:97,8:113}
def OR(L):
 if not L:return -C.true
 if len(L)==1:return L[0]
 z=C.var();C.add(-z,*L)
 for x in L:C.add(-x,z)
 return z
def wsum(terms):
 B=[[]]
 for x,w in terms:
  if x==-C.true:continue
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
 for v in B:
  q=list(v)+([carry] if carry is not None else [])
  if len(q)==3:s,carry=full(C,*q)
  elif len(q)==2:s=xor2(C,*q);carry=and2(C,*q)
  elif len(q)==1:s=q[0];carry=None
  else:s=-C.true;carry=None
  out.append(s)
 if carry is not None:out.append(carry)
 return out
def bitvals(x):return [(v,1<<i) for i,v in enumerate(x) if v!=-C.true]
def compare(a,b,guard=None):
 # literal g is a>b; update from least-significant to most.
 z=-C.true
 for i in range(max(len(a),len(b))):
  x=a[i] if i<len(a) else -C.true;y=b[i] if i<len(b) else -C.true
  z=OR([and2(C,x,-y),and2(C,-xor2(C,x,y),z)])
 C.add(*([guard] if guard is not None else []),-z)
def bound(bits,b,guard=None):
 k=len(bits)
 for i,v in enumerate(bits):
  if b>>i&1:continue
  C.add(*([guard] if guard is not None else []),*[-bits[j] if b>>j&1 else bits[j] for j in range(i+1,k)],-v)
select={};axis={}
for i in range(7):
 for a in range(3):
  u=O[(i,),(a,)]
  select[i,a]=[and2(C,u[n-1],-u[n]) for n in range(26,39)]
 for h in range(4,9):
  vals=E[h];B=[]
  for a in range(3):
   z=select[i,a]
   B.extend((OR([x for x,v in zip(z,vals) if v>>j&1]),1<<j) for j in range(max(vals).bit_length()))
  axis[i,h]=wsum(B)
print('shared marginal envelope variables',C.n-prior['nv'],flush=True)
for T,u in RT.items():
 for h in range(4,9):
  g=OR([O[T,y][h] for y in itertools.product(range(3),repeat=3)]) if h<8 else None
  bound(u,maxima[h],g)
  for i in T:
   compare(u,axis[i,h],g)
   if h==4:
    # A plane of 9 cells each at most4 cannot have count37/38.
    for a in range(3):C.add(g,-O[(i,),(a,)][36])
# Direct unconditional sum bound and cost-square bounds (already implied).
le(C,d['Rb'],35*113)
if 'P2' in d:le(C,d['P2'],35*113**2)
if 'A2' in d:le(C,d['A2'],7*(15*113)**2)
C.dump(sys.argv[3]);json.dump(dict(nv=C.n,nc=len(C.C)),open(sys.argv[3]+'.meta','w'))
print('conditional projection cost envelope delta',C.n-prior['nv'],len(C.C),flush=True)
