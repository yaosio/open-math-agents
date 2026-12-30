from itertools import product
from pathlib import Path
import tarfile,random
T={}
for l in Path('../scratch-cache/eisenstein-mod36-lattice-charge.log').read_text().splitlines():
 if l.startswith('charge '):
  a,b,f,*_=map(int,l.split()[1:]);T[a,b]=f
V=list(product(range(3),repeat=7));rng=random.Random(373)
C=[a for a in V if any(a) and next(x for x in a if x)==1]
with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
 for nm in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
  W=[tuple(map(int,l)) for l in tar.extractfile(nm).read().decode().splitlines() if len(l)==7]
  assert len(W)==99 and len(set(W))==99 and min(sum(a!=b for a,b in zip(x,y)) for i,x in enumerate(W) for y in W[:i])>=3
  # deliberately extend by one word, not a valid 100-code; choose point
  # with fewest conflicts with existing code, and reproducibly tie-break.
  Z=set(W);w=min((v for v in V if v not in Z),key=lambda v:(sum(sum(a!=b for a,b in zip(v,x))<3 for x in W),v))
  bad=sum(sum(a!=b for a,b in zip(w,x))<3 for x in W);W.append(w)
  low=[0]*8;act=[0]*8;equal=[0]*8
  for a in C:
   k=sum(bool(x) for x in a);n=[0]*3
   for x in W:n[sum(i*j for i,j in zip(a,x))%3]+=1
   u,v=n[0]-n[2],n[1]-n[2];f=(u*u-u*v+v*v-1)//3;m=T[u%36,v%36]
   assert m<=f;act[k]+=f;low[k]+=m;equal[k]+=int(m==f)
  print(nm,'size100 pseudo-code conflicts',bad,'actual',sum(act),'lower',sum(low),'exact terms',sum(equal),'of',len(C),'byweight actual',act[1:],'lower',low[1:])
