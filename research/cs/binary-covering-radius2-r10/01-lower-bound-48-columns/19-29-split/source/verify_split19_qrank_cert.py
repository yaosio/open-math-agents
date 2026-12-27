"""Solver-free exact verification of the final A48 spectral contradiction."""
from pathlib import Path
from itertools import product
from math import comb
import json
A,B,E=19,29,39
C=json.loads(Path(__file__).with_name('split19-qrank-cert.json').read_text())
def K(n,k,w):
 return sum((-1)**j*comb(w,j)*comb(n-w,k-j) for j in range(max(0,k-(n-w)),min(k,w)+1))
V=[]
for p,q in product(range(1,10,2),repeat=2):
 if p+q<=10:
  x=p if (p-A)%4==0 else -p
  y=q if (q-B)%4==0 else -q
  V.append((x,y,x*y))
M=[[1,x*x,y*y,x,y,z,int(abs(x+y)==4)] for x,y,z in V]
expected={(qr,a,b,e) for qr in (0,192) for a,b,e in product((0,1),(0,1),range(9) if qr==0 else (0,))}
seen=set()
for c in C:
 qr,a,b,e=(c[k] for k in ('qrank','a0','b0','e0'))
 assert (qr,a,b,e) not in seen and (qr,a,b,e) in expected
 seen.add((qr,a,b,e))
 rhs=[511,512*A-A*A,512*B-B*B,512*a-A,512*b-B,512*e-E,qr]
 y=c['eq'];assert len(y)==7 and all(type(t)==int for t in y)
 vals=[sum(t*u for t,u in zip(row,y)) for row in M];margin=sum(t*u for t,u in zip(rhs,y))
 for c2 in c['ineq']:
  i,j,k=c2['k'];z=c2['mult'];assert type(z)==int and z>=0
  if [i,j,k]==[-1,0,0]:
   row=[s*s for x,y,s in V];h=512*123-E*E
  else:
   assert min(i,j,k)>=0 and i+j+k<=3
   row=[-K(A,i,(A-x)//2)*K(B,j,(B-y)//2)*K(E,k,(E-s)//2) for x,y,s in V]
   h=comb(A,i)*comb(B,j)*comb(E,k)
  vals=[a+z*b for a,b in zip(vals,row)];margin+=z*h
 assert min(vals)>=0 and margin==c['margin'] and margin<0,(qr,a,b,e,vals,margin)
assert seen==expected
print('All 40 exact integer Farkas certificates verified, 15 character types, degree ≤3.')
