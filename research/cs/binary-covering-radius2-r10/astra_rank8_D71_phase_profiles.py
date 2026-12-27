from itertools import product
from functools import cache
from collections import Counter
def parity(x):return x.bit_count()&1
def q(x,d):return sum((x>>(2*i)&3)==3 for i in range(d//2))%2
@cache
def part_profiles(d,pol):
 # exhaustive linear parts for 3 Boolean quadratics with specified polar bits.
 # for nonzero polar, complete-square sum; precompute exact sign.
 W=[[sum((-1)**(p*q(x,d)+parity(a&x))for x in range(1<<d))for a in range(1<<d)]for p in (0,1)]
 out=set()
 for a,b,c in product(range(1<<d),repeat=3):
  ls=[0,a,b,a^b,c,a^c,b^c,a^b^c]
  V=[W[parity(i&pol)][ls[i]]for i in range(8)]
  hist=tuple(sum(v*(-1)**parity(i&j)for j,v in enumerate(V))//8 for i in range(8))
  assert min(hist)>=0 and sum(hist)==1<<d
  out.add(hist)
 return sorted(out)
@cache
def profiles(pol2,pol6):
 A=part_profiles(2,pol2);B=part_profiles(6,pol6);out=set()
 for a,b in product(A,B):
  full=tuple(sum(a[j]*b[i^j]for j in range(8))for i in range(8))
  big=tuple(a[j]-int(j==0)for j in range(8))
  small=tuple(full[j]-a[j]for j in range(8))
  out.add((big,small))
 return sorted(out)
def polars(n,ranks):
 # Z_i has polar B_i + [n_i=2 mod4]*B.
 br=[(0,0)if r==0 else (1,0)if r==2 else (0,1)if r==6 else (1,1)for r in ranks]
 pp=[(a^(n0%4==2),b^(n0%4==2))for (a,b),n0 in zip(br,n)]
 assert sum(a for a,b in pp)%2==0 and sum(b for a,b in pp)%2==0
 return tuple(sum(z[j]<<i for i,z in enumerate(pp[:3]))for j in range(2))
if __name__=='__main__':
 import json
 x=json.load(open('astra-rank8-D71-final-fourier.json'))['live']
 for p in set(polars(t[0][-1],t[2])for t in x):
  print(p,len(part_profiles(2,p[0])),len(part_profiles(6,p[1])),len(profiles(*p)),flush=True)
