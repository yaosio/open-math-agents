"""Validate new near-codes and 99-word parents; compare isometry invariants."""
from pathlib import Path
from itertools import combinations
import json,numpy as np
F=np.array([[(i//3**(6-j))%3 for j in range(7)] for i in range(2187)],dtype=np.int8);D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
p=Path('/tmp/a373-anchor458-combined-parents.txt').read_text().splitlines();old=[tuple(sorted(map(int,l.split()))) for l in p[1:]];assert len(old)==int(p[0]);seen=set(old)
def signature(q):
 z=D[np.ix_(q,q)];e=tuple(int(np.count_nonzero(z==j)//2) for j in range(3,8))
 s=tuple(sorted(map(int,np.sum(z==3,axis=1))))
 m=tuple(sorted(tuple(sorted(np.bincount(F[list(q),j],minlength=3))) for j in range(7)))
 return e,s,m
sig={signature(q) for q in old};new=[];fresh=0;near=[]
files=sorted(Path('/tmp').glob('a373-two-move-35-774-near-*.txt'))+sorted(Path('/tmp').glob('a373-bucket-pair-35-776-near-*.txt'))
for p in files:
 a=tuple(sorted(map(int,p.read_text().split())));assert len(a)==100 and len(set(a))==100 and all(0<=w<2187 for w in a)
 E=[(x,y) for x,y in combinations(a,2) if D[x,y]<3];assert len(E)==1,(p,E)
 near.append(a)
 for w in E[0]:
  q=tuple(x for x in a if x!=w);assert len(q)==99 and all(D[x,y]>=3 for x,y in combinations(q,2))
  if q in seen:continue
  seen.add(q);new.append(q);s=signature(q)
  if s not in sig:sig.add(s);fresh+=1
print('verified near',len(near),'new valid 99 parents',len(new),'new distinct isometry-invariant signatures',fresh,flush=True)
Path('/tmp/a373-new-near-parents.txt').write_text(str(len(old)+len(new))+'\n'+'\n'.join(' '.join(map(str,q)) for q in old+new)+'\n')
Path('/tmp/a373-new-near100.json').write_text(json.dumps(near))
