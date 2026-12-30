"""Translate verified per-projection integer facets to exact degree4
global moment inequalities, omitting n6plus (higher degree indicator).
"""
import numpy as np,sys,json
from itertools import product
from math import comb,gcd
from pathlib import Path
from scipy.sparse import csr_matrix,save_npz
p=Path('scratch-cache/four-point-100-pub');v=np.load(str(p)+'-strong-candidate.npy');nv=len(v)
B=np.zeros(nv,dtype=object);P2=B.copy();F2=B.copy();J3=B.copy();J4=B.copy();one=B.copy();one[0]=1
f=lambda t:(t-3)*(t-4)//2
a=[f(j)**2 for j in range(5)];co=[]
for _ in range(5):co.append(a[0]);a=[a[j+1]-a[j] for j in range(len(a)-1)]
for line in open('/tmp/a373-four-point-ambient-axes.txt'):
 i,k,amb,*rest=map(int,line.split());pairs=[(a,b) for a in range(k) for b in range(a)];ds=rest[:len(pairs)];W=np.array(rest[len(pairs):]).reshape(k,7)
 mono=sum(len(set(W[:,j]))==1 for j in range(7)) if k else 0
 if k==0:F2[i]=945*co[0]
 else:F2[i]=amb*(comb(mono,3) if mono>=3 else 0)*co[k]
 if k==3:J3[i]=amb*(comb(mono,3) if mono>=3 else 0)
 if k==4:J4[i]=amb*(comb(mono,3) if mono>=3 else 0)
 if k<2:continue
 d3=[comb(7-d,3) if 7-d>=3 else 0 for d in ds]
 if k==2:B[i]=amb*d3[0]
 for p1,p2 in product(pairs,repeat=2):
  if len(set(p1+p2))==k:
   a,b=p1;c,d=p2;mono=int(np.sum((W[a]==W[b])&(W[c]==W[d])))
   P2[i]+=amb*(comb(mono,3) if mono>=3 else 0)
R=B-4830*one;P2=P2-276*B+35*138**2*one
# exact binomial polynomial identity across every t, summed.
diff=F2-(31290*one+19*R-12*J3+6*J4)
assert all(x==0 for x in diff[2:]),[(i,x) for i,x in enumerate(diff) if x][:10]
assert int(diff[0])*2187+int(diff[1])*100==0, diff[:2]
print("exact polynomial identity on fixed-cardinality face",diff[:2].tolist(),flush=True)
V=[R,J3,J4,F2,P2]
print('old candidate moments R,J3,J4,F2,P2',np.array([float(x@v)/(2187/100) for x in V]),flush=True)
rows=[];labels=[];seen=set()
for r in json.load(open(sys.argv[1])):
 a=r['coeff'];b=r['rhs']
 # eliminate count k via 0<=k<=10 if term nonzero.
 if a[5]>0:pass
 elif a[5]<0:b-=10*a[5]
 # because a5*k >= min(0,10*a5), bound remaining <= b-min
 z=sum(c*x for c,x in zip(a,V))-35*b*one
 g=0
 for x in z:g=gcd(g,int(x))
 if not g:continue
 z=np.array([int(x)//g for x in z],np.int64);key=z.tobytes()
 if key in seen:continue
 seen.add(key);rows.append(z);labels.append((a,b))
A=np.array(rows,np.int64);vals=A@v
print('unique degree4 rows',len(A),'violated',sum(vals>1e-6), 'max',vals.max(),flush=True)
for i in np.argsort(-vals)[:12]:print('facet',labels[i],'normalized excess',vals[i],flush=True)
save_npz(str(p)+'-projection-histogram-facets.npz',csr_matrix(A))
np.save(str(p)+'-projection-histogram-facet-values.npy',vals)
json.dump(labels,open(str(p)+'-projection-histogram-facet-labels.json','w'))
