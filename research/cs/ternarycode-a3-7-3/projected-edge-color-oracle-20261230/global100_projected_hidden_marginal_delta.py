"""Proven size-100 singleton/pair/triple occupancy caps for missing axes.
Counts from transformed label atoms, reuse visible-axis triple counts
to derive mixed pair and hidden-pair marginals. No assumption on how
hidden labels distribute. Global caps same as existing visible
projected constraints: singleton [26,38], pair <=18, triple <=8.
"""
import sys,json,itertools as I
from cnf_counter import CNF
from binary_count import binsum,full,xor2,and2,le,ge
from global100_line_intersection_parity import F
m=json.load(open(sys.argv[1]));Z=m['Z'];C=CNF(m['nv'])
P=list(I.product(range(3),repeat=2))
A=[(2*(s+t)%3,2*(s-t)%3) for s,t in P]
def sum_bits(rows):
 B=[[] for _ in range(max(map(len,rows)))]
 for row in rows:
  for i,x in enumerate(row):B[i].append(x)
 i=0
 while i<len(B):
  while len(B[i])>2:
   a,b,c=B[i][-3:];B[i][-3:]=[];s,z=full(C,a,b,c);B[i].append(s)
   if i+1==len(B):B.append([])
   B[i+1].append(z)
  i+=1
 out=[];carry=None
 for row in B:
  v=list(row)+([carry] if carry is not None else [])
  if len(v)==3:s,carry=full(C,*v)
  elif len(v)==2:s=xor2(C,*v);carry=and2(C,*v)
  elif len(v)==1:s=v[0];carry=None
  else:s=-C.true;carry=None
  out.append(s)
 if carry is not None:out.append(carry)
 return out
U={}
for j in range(5):
 for s in range(3):
  for h in range(9):
   z=binsum(C,[Z[i][h] for i,x in enumerate(F) if x[j]==s]);le(C,z,8);U[j,s,h]=z
  for k,a in I.product(range(2),range(3)):
   z=sum_bits([U[j,s,h] for h in range(9) if A[h][k]==a]);le(C,z,18)
V={}
for h in range(9):
 z=sum_bits([U[0,s,h] for s in range(3)]);le(C,z,18);V[h]=z
for k,a in I.product(range(2),range(3)):
 z=sum_bits([V[h] for h in range(9) if A[h][k]==a]);ge(C,z,26);le(C,z,38)
C.dump(sys.argv[2]);print('hidden mixed delta',C.n-m['nv'],len(C.C),'vars top',C.n)
