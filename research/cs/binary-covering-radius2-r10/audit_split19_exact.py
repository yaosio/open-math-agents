"""Independent arithmetic replay for root's 19/29 rank0 and rank4 certificates.
Uses only stdlib and constructs every row from definitions."""
from pathlib import Path
import json
from math import comb
from itertools import product
P=Path(__file__).parent
certs=json.loads((P/'split19-qrank-cert.json').read_text())
A,B,E=19,29,39
V=[(x,y,x*y) for x in range(-9,10,2) for y in range(-9,10,2)
 if x%4==A%4 and y%4==B%4 and abs(x)+abs(y)<=10]
# root order by increasing absolute x,y
V.sort(key=lambda a:(abs(a[0]),abs(a[1])))
assert len(V)==15
def K(n,j,w):
 return sum((-1)**i*comb(w,i)*comb(n-w,j-i)
  for i in range(max(0,j-(n-w)),min(j,w)+1))
keys=set()
for c in certs:
 qr,a0,b0,e0=(c[k] for k in ['qrank','a0','b0','e0'])
 key=(qr,a0,b0,e0);assert key not in keys;keys.add(key)
 rhs=[511,512*A-A*A,512*B-B*B,512*a0-A,512*b0-B,512*e0-E,qr]
 # transpose: per spectrum type coefficient contributions
 C=[[1,x*x,y*y,x,y,z,int(abs(x+y)==4)] for x,y,z in V]
 eq=c['eq'];assert len(eq)==7 and all(isinstance(v,int) for v in eq)
 total=[sum(a*b for a,b in zip(eq,row)) for row in C]
 margin=sum(a*b for a,b in zip(eq,rhs))
 for r in c['ineq']:
  i,j,k=r['k'];mult=r['mult'];assert isinstance(mult,int) and mult>0
  if (i,j,k)==(-1,0,0):
   L=[z*z for x,y,z in V];R=512*123-E*E
  else:
   assert 0<=i<=A and 0<=j<=B and 0<=k<=E
   L=[-K(A,i,(A-x)//2)*K(B,j,(B-y)//2)*K(E,k,(E-z)//2) for x,y,z in V]
   R=comb(A,i)*comb(B,j)*comb(E,k)
  total=[a+mult*b for a,b in zip(total,L)]
  margin+=mult*R
 assert min(total)>=0 and margin==c['margin']<0,(key,min(total),margin)
expect={(0,a,b,e) for a,b,e in product((0,1),(0,1),range(9))}|{(192,a,b,0) for a,b in product((0,1),repeat=2)}
assert keys==expect
# Independent finite integer partition proof of sum e^2 bound.
best=0;bestp=None
def rec(rem,hi,odd,ss,p):
 global best,bestp
 if rem==0:
  if odd>=27 and ss>best:best,bestp=ss,p
  return
 if odd+rem<27:return
 for x in range(min(hi,rem),0,-1):
  rec(rem-x,x,odd+x%2,ss+x*x,p+(x,))
rec(39,8,0,0,())
assert best==123
print('all',len(keys),'exact certificates pass; parity-support squared-sum max',best,bestp)
