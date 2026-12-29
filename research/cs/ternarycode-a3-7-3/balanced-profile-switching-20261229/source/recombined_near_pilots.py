"""Generate exact one-defect 100 arrangements by adding a word that conflicts
with exactly one word of a verified 99 parent. Select diverse new signatures;
not an exhaustive isometry classification."""
import numpy as np,json,glob,random
from itertools import product
from pathlib import Path
F=np.array(list(product(range(3),repeat=7)));D=np.count_nonzero(F[:,None]!=F[None,:],axis=2).astype(np.uint8);B=D<3;ix={tuple(w):i for i,w in enumerate(F)}
def sig(W):
 d=D[np.ix_(W,W)];bad=np.argwhere(np.triu((d<3)&(d>0),1))
 if len(bad)!=1:return None
 a,b=bad[0];return tuple(np.bincount(d[np.triu_indices(100,1)],minlength=8)),tuple(sorted(tuple(np.bincount(d[j],minlength=8)) for j in (a,b)))
old={sig(A) for A in json.load(open('/tmp/a373-near100-witnesses.json'))}
for f in glob.glob('/tmp/a373-hole-tabu-*-near-*.txt'):
 old.add(sig([ix[tuple(map(int,w))] for w in Path(f).read_text().split()]))
P=[np.array(A,dtype=int) for A in json.load(open('/tmp/a373-recombined-99-codes.json'))];rows=[];M={}
for i,A in enumerate(P):
 c=B[:,A].sum(axis=1);eligible=np.flatnonzero(c==1);eligible=np.setdiff1d(eligible,A)
 zero=np.setdiff1d(np.flatnonzero(c==0),A)
 if len(zero):
  W=np.r_[A,zero[0]];assert np.all(D[np.ix_(W,W)]+100*np.eye(100)>=3)
  Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,F[w])) for w in W)+'\n');print('ANSWER');raise SystemExit
 rows.append((i,len(eligible)))
 for w in eligible:
  W=np.r_[A,w].tolist();s=sig(W);assert s is not None
  if s in old:continue
  M.setdefault(s,(i,int(w),W))
print('parents',len(P),'one-defect additions',sum(n for _,n in rows),'new exact invariant signatures',len(M),'max additions',max(n for _,n in rows))
rng=random.Random(20261229);R=list(M.values());rng.shuffle(R)
# Diverse greedily chosen pilots avoid staying in a tiny local region.
S=[];sets=[]
while R and len(S)<64:
 sample=rng.sample(range(len(R)),min(256,len(R)))
 j=max(sample,key=lambda j:(min((100-len(set(R[j][2])&a) for a in sets),default=100),rows[R[j][0]][1]))
 i,w,A=R.pop(j);S.append(dict(parent=i,added=w,words=A));sets.append(set(A))
json.dump(S,open('/tmp/a373-recombined-near-pilots.json','w'))
print('selected',len(S),'minimum pair distance',min(100-len(a&b) for i,a in enumerate(sets) for b in sets[:i]))
