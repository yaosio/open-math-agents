"""Exact restricted affine-component model for parity-hyperplane
one-delete/two-add repair, with different linear slopes for each even
component. Cross-component conflict iff offset difference lies in a
small linear span; dual witness h provides compact SAT constraints."""
import itertools,sys,time
from pathlib import Path
from pysat.solvers import Solver
A=[a for a in range(32)if a.bit_count()%2==0];idx={a:i for i,a in enumerate(A)};N=len(A)
class CNF:
 def __init__(self):self.v=0;self.E=[]
 def new(self):self.v+=1;return self.v
 def add(self,*a):self.E.append(list(a))
 def xor(self,a,b,z):
  self.add(-a,-b,-z);self.add(a,b,-z);self.add(a,-b,z);self.add(-a,b,z)
 def parity(self,V):
  a=V[0]
  for b in V[1:]:
   t=self.new();self.xor(a,b,t);a=t
  return a
for T in [5,1]:
 start=time.monotonic();f=CNF()
 # character tables of each slope column and the offset, q=5
 P={}
 for a in A:
  for q in range(6):
   for j in range(4):P[a,q,1<<j]=f.new()
   for h in range(1,16):
    if h.bit_count()==1:continue
    z=h&-h;P[a,q,h]=f.new();f.xor(P[a,q,z],P[a,q,h^z],P[a,q,h])
   if q<5:
    f.add(P[a,q,1],P[a,q,2]);f.add(P[a,q,4],P[a,q,8])
  # two distinct nonzero-halves slope vectors for each coordinate pair.
  for i,j in itertools.combinations(range(5),2):
   dg=[]
   for h in (1,2,4,8):
    v=f.new();f.xor(P[a,i,h],P[a,j,h],v);dg.append(v)
   f.add(*dg)
 # Every pair of even components at Hamming distance 2 has an affine
 # separating character annihilating both changing columns and agreeing
 # on every other slope, but differing on the constant term.
 for i,a in enumerate(A):
  for b in A[:i]:
   s=a^b
   if s.bit_count()!=2:continue
   W=[]
   for h in range(1,16):
    z=f.new();W.append(z)
    for k in range(5):
     x,y=P[a,k,h],P[b,k,h]
     if s>>k&1:f.add(-z,-x);f.add(-z,-y)
     else:f.add(-z,-x,y);f.add(-z,x,-y)
    x,y=P[a,5,h],P[b,5,h];f.add(-z,x,y);f.add(-z,-x,-y)
   f.add(*W)
 # Conditions from two new odd prefixes, omitted labels 0 and T.
 for u,t in [(1,0),(2,T)]:
  for a in A:
   q=a^u
   if q.bit_count()!=1:continue
   for b in range(32):
    if a==0 and b==0:continue
    r=(q|b).bit_count()
    if r>2:continue
    z=[]
    for j in range(4):
     x=f.parity([P[a,5,1<<j]]+[P[a,k,1<<j]for k in range(5)if b>>k&1]);z.append(-x if t>>j&1 else x)
    if r==1:f.add(*z[:2]);f.add(*z[2:])
    else:f.add(*z)
 print('new labels',0,T,'variables',f.v,'clauses',len(f.E),'build',time.monotonic()-start,flush=True)
 with Solver(name='cadical195',bootstrap_with=f.E)as s:
  for bd in [10000,100000,1000000]:
   s.conf_budget(bd);r=s.solve_limited(expect_interrupt=True)
   print('budget',bd,'SAT',r,'time',time.monotonic()-start,flush=True)
   if r:
    z=set(s.get_model());C=[]
    def val(a,k):return sum(h for h in (1,2,4,8)if P[a,k,h]in z)
    for a in A:
     for b in range(32):
      if a==0 and b==0:continue
      v=val(a,5)
      for j in range(5):
       if b>>j&1:v^=val(a,j)
      C.append(''.join(str((a>>j&1)+2*(b>>j&1))for j in range(5))+str(v&3)+str(v>>2))
    C.extend(['1000000','01000'+str(T&3)+str(T>>2)])
    assert len(C)==513 and len(set(C))==513 and all(sum(x!=y for x,y in zip(a,b))>=3 for a,b in itertools.combinations(C,2))
    Path('answer-7-3-affine-variable-slopes.txt').write_text('\n'.join(C)+'\n');print('FOUND',len(C));sys.exit()
   if r is False:break
