"""Independent replay using vectorized charge table and ordered DP."""
import itertools,numpy as np
from pathlib import Path
from math import comb
charge={};patterns={}
for l in Path('../scratch-cache/global-fourier-variance-envelope.txt').read_text().splitlines():
 t,*x=l.split();v=list(map(int,x))
 if t=='charge':k,*a=v;charge[k]=a
 elif t=='pattern':b,c0,c1,c2,*a=v;patterns[b,c0,c1,c2]=a
# Exact modular norm formula: after affine translation to mean0,
# centered variance q=2x mod3 when counts residues (1+x,x,x);
# normalized energy (sum n_i^2−3334)/2 ≡ x = 2q mod3.
for x in range(3):
 r=[(1+x)%3,x,x];q=(r[1]+r[2])%3
 assert ((sum(v*v for v in r)-3334)*2)%3==2*q%3
for k in range(1,6):
 edges=list(itertools.combinations(range(k),2))
 C=np.array(list(itertools.product(range(3),repeat=len(edges))),dtype=np.int64).reshape(3**len(edges),len(edges))
 signs=np.array([(1,*s) for s in itertools.product((1,2),repeat=k-1)],dtype=np.int64)
 Q=np.array([2*signs[:,a]*signs[:,b] for a,b in edges],dtype=np.int64).reshape(len(edges),len(signs))
 S=C@Q
 a=[int(((2*(S+d))%3).sum(1).min()) for d in range(3)]
 assert charge[k]==a,(k,a,charge[k])
 print('verified charge',k,a)
for k in (6,7):charge[k]=[(2*(1<<(k-1))*d)%3 for d in range(3)]
types=[]
for a in range(26,39):
 for b in range(a,39):
  c=100-a-b
  if b<=c<=38:types.append((a*a+b*b+c*c,(b+c-(b+2*c)**2)%3))
S={(0,0,0,0)}
for j in range(7):
 R=set()
 for m,*p in S:
  for n,v in types:
   q=p.copy();q[v]+=1;R.add((m+n,*q))
 S=R
actual={}
def C(n,k):return comb(n,k) if 0<=k<=n else 0
for m,a,b,c in S:
 key=((m-700)//2,a,b,c);F=[]
 for k in range(1,8):
  F.append(sum(C(a,x)*C(b,y)*C(c,k-x-y)*charge[k][(y+2*(k-x-y))%3] for x in range(a+1) for y in range(b+1) if 0<=k-x-y<=c))
 actual[key]=F
assert actual==patterns
print('verified patterns',len(actual),'B1 values',len(set(k[0] for k in actual)))
upper=max((90090+10*(b-11319)-3*F[2]-2*F[3]-5*F[6])//81 for (b,*_),F in actual.items())
assert upper==1145
print('EXACT integer E3 upper',upper)
for b in (11604,11605):print(b,[x for k,x in actual.items() if k[0]==b])
