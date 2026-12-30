"""Independent exact residual-corrected dual replay for the 100-word
four-point moment model. This validates combination algebra; mathematical
validity of source rows is a separate, necessary premise."""
from scipy.sparse import load_npz
from pathlib import Path
from fractions import Fraction
import numpy as np,json,sys
p=Path(sys.argv[1]);kind=sys.argv[2] if len(sys.argv)>2 else 'b3';A=load_npz(str(p)+'-'+kind+'-certificate-A.npz');b=np.load(str(p)+'-'+kind+'-certificate-b.npy');z=json.load(open(str(p)+'-'+kind+'-certificate.json'))
D=int(z['den']);M=100;N=2187;eq=z['eq'];obj=z['obj'];assert (obj[5]==28000 and obj[6]==56000 and sum(obj)==84000) if kind=='b3' else (obj[6]==14000 and sum(obj)==14000)
r=[D*int(x) for x in obj];c=0;seen=set()
for i,y in z['multipliers']:
 y=int(y);assert 0<=i<A.shape[0] and i not in seen and (i<eq or y<=0);seen.add(i)
 c+=y*int(b[i])
 for j,a in zip(A.indices[A.indptr[i]:A.indptr[i+1]],A.data[A.indptr[i]:A.indptr[i+1]]):r[int(j)]-=y*int(a)
assert r==list(map(int,z['residual']))
num=M*(c+r[1]+sum(min(0,x) for x in r[2:]))+N*r[0]
L=Fraction(num,M*D);assert L==Fraction(int(z['lower_num']),int(z['lower_den']))
ceil=-(-L.numerator//L.denominator);assert ceil==z['integer_lower']
print('exact dual replay PASS','integer lower',ceil,'raw',float(L),'nonzero rows',len(seen))
