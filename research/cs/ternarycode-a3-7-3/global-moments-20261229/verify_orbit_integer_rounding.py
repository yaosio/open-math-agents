"""Replay exact rational dual and integer-count rounding chain, independent
of numerical optimizer and active-row selection."""
from fractions import Fraction
from collections import Counter
from math import factorial
import numpy as np,json
z=np.load('/tmp/a373-root-psd-rootcount-lp.npz');AE=z['eq'].astype(np.int64);BE=z['be'].astype(np.int64);A=list(z['ub'].astype(np.int64));B=list(z['bu'].astype(np.int64));bounds=z['bounds'].astype(np.int64);keys=z['keys'];n=len(keys)
def volume(k):
 q=[int(k)//8**j%8 for j in range(4)];e=7-sum(q);den=1
 for x in q+[e]:den*=factorial(x)
 v=factorial(7)//den;den=1
 for x in Counter(q[:3]).values():den*=factorial(x)
 return v*(factorial(3)//den)*2**sum(q)
V=[volume(k) for k in keys];assert sum(V)==2187**2
R=json.load(open('/tmp/a373-orbit-integer-rounding-records.json'))
for r in R:
 j=r['variable'];sign=r['sign'];cert=r['certificate'];scale=cert['scale'];y=cert['y'];u=cert['u'];assert scale>0 and all(0<=i<len(AE) for i,v in y) and all(0<=i<len(A) and v<=0 for i,v in u)
 c=[0]*n;c[j]=sign;coef=[0]*n;obj=0
 for L,M,b in [(y,AE,BE),(u,A,B)]:
  for i,v in L:
   obj+=v*int(b[i]);a=M[i]
   for k in np.flatnonzero(a):coef[k]+=v*int(a[k])
 for k,(l,h) in enumerate(bounds):
  delta=c[k]*scale-coef[k];obj+=delta*int(l if delta>=0 else h)
 exact=Fraction(obj,scale);assert exact==Fraction(r['exact'])
 q=exact*Fraction(100*V[j],6);k=-((-q.numerator)//q.denominator)
 assert r['count']==(k if sign==1 else -k) and r['row']==len(A)
 row=np.zeros(n,np.int64);row[j]=-sign*100*V[j];A.append(row);B.append(-6*k)
print('VERIFIED exact integer-rounding chain',len(R),'cuts')
print('pair distance bounds',[(r['orbit']//64,r['sign'],r['count']) for r in R if int(r['orbit'])%64==0 and 0<int(r['orbit'])<=448])
