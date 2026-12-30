"""Strengthen E3's existential witness using observed four-coordinate counts.
Each distance-three pair appears in four triple projections, and each
selected four-projection inside four triples. For every missing fourth
coordinate, its three symbol counts have at least the balanced number
of within-symbol pairs. Thus 4E3 >= 4B4_partial + sum_{T,y}(4-s_T) f(n_Ty).
No assumed equalities between the existential E3 and actual word pairs.
"""
import sys,json,itertools as I
from math import comb
from cnf_counter import CNF
from binary_count import full,xor2,and2,ge
m=json.load(open(sys.argv[1]));d=json.load(open(sys.argv[2]));C=CNF(d['nv']);O={(tuple(T),tuple(y)):u for T,y,u in m['occ']}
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
 for row in B:
  r=list(row)+([carry] if carry is not None else [])
  if len(r)==3:s,carry=full(C,*r)
  elif len(r)==2:s=xor2(C,*r);carry=and2(C,*r)
  elif len(r)==1:s=r[0];carry=None
  else:s=-C.true;carry=None
  out.append(s)
 if carry is not None:out.append(carry)
 return out
f=[sum(comb((t+j)//3,2) for j in range(3)) for t in range(9)]
assert f==[0,0,0,0,1,2,3,5,7]
S=[tuple(s) for s in m['cover']]
# sum of negative coefficients by negated bits, move constant to RHS
Q=[];rhs=0
def sub(v,w):
 global rhs
 if w:Q.append((-v,w));rhs+=w
for (T,y),u in O.items():
 if len(T)==4:
  for j,v in enumerate(u):
   if j:sub(v,4*j)
 elif len(T)==3:
  missing=4-sum(set(T)<=set(s) for s in S)
  assert 0<=missing<=3
  for j in range(1,9):sub(u[j-1],missing*(f[j]-f[j-1]))
for j,v in enumerate(d['freeE3']):Q.append((v,4<<j))
bits=wsum(Q);ge(C,bits,rhs)
C.dump(sys.argv[3]);json.dump(dict(nv=C.n,nc=len(C.C),freeE3=d['freeE3']),open(sys.argv[3]+'.meta','w'))
print('partial fourth-moment balanced missing axes',C.n-d['nv'],len(C.C),flush=True)
