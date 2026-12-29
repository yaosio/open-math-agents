"""Select varied exact99 switch parents by invariant signatures and number
of one-defect extensions. Every selected code independently checked."""
import numpy as np,json,random,collections,time
from itertools import product
from pathlib import Path
F=np.array(list(product(range(3),repeat=7)));D=np.count_nonzero(F[:,None]!=F[None,:],axis=2).astype(np.uint8);bad=D<3
def sig(A):
 d=D[np.ix_(A,A)];assert len(A)==99 and np.all(d+100*np.eye(99)>=3)
 return tuple(np.bincount(d[np.triu_indices(99,1)],minlength=8)),tuple(sorted(np.sum(d==3,axis=1)))
old=json.load(open('/tmp/a373-recombined-99-codes.json'));O={sig(A) for A in old};M={};t=time.monotonic()
with open('/tmp/a373-switched-99-codes.txt') as f:
 n=int(f.readline())
 for l in f:
  A=list(map(int,l.split()));s=sig(A)
  if s in O or s in M:continue
  cnt=bad[:,A].sum(axis=1);outside=np.ones(2187,dtype=bool);outside[A]=False;zero=np.flatnonzero(outside&(cnt==0))
  if len(zero):
   Q=A+[int(zero[0])];assert np.all(D[np.ix_(Q,Q)]+100*np.eye(100)>=3)
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,F[w])) for w in Q)+'\n');print('ANSWER verified');raise SystemExit
  M[s]=(int(np.count_nonzero(outside&(cnt==1))),A)
print('switched source',n,'new signatures',len(M),'secs',time.monotonic()-t,flush=True)
R=list(M.values());R.sort(reverse=True,key=lambda q:q[0]);rng=random.Random(20261229)
S=R[:64]+rng.sample(R[64:],min(64,len(R)-64));P=old[:67]+[A for _,A in S];print('selected',len(P),'max near extensions',R[0][0])
counts=collections.Counter()
Q=[set(A) for A in P]
for i in range(len(P)):
 for j in range(i+1,len(P)):counts[len(Q[i]&Q[j])//10*10]+=1
print('overlap hist',dict(sorted(counts.items())))
json.dump(P,open('/tmp/a373-switched-selected-parents.json','w'))
Path('/tmp/a373-switched-selected-parents.txt').write_text(str(len(P))+'\n'+'\n'.join(' '.join(map(str,A)) for A in P)+'\n')
