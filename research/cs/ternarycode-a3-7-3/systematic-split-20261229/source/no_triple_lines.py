"""All weight-three affine lines in F3^7, exactly the forbidden full triple fibers."""
from itertools import product,combinations
import json,time
F=list(product(range(3),repeat=7));ix={w:i for i,w in enumerate(F)}
def lines():
 out=set()
 for J in combinations(range(7),3):
  for ss in product((1,2),repeat=2):
   v=[0]*7
   for j,s in zip(J,(1,)+ss):v[j]=s
   # choose unique coset representative with first varying coordinate zero
   for a in F:
    if a[J[0]]:continue
    z=tuple(sorted(ix[tuple((x+t*y)%3 for x,y in zip(a,v))] for t in range(3)));out.add(z)
 assert len(out)==35*4*729
 return out
if __name__=='__main__':
 t=time.monotonic();L=lines();print('all forbidden triple lines',len(L),'seconds',time.monotonic()-t);json.dump(sorted(L),open('/tmp/a373-no-triple-lines.json','w'))
