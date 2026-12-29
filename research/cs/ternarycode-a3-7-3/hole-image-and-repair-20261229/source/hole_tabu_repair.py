"""Select genuinely distinct-looking near-codes by exact local signatures,
then exact bounded repair (not all isometry classes or all repairs)."""
import numpy as np,glob,json,itertools,subprocess,time,sys
from pathlib import Path
F=np.array(list(itertools.product(range(3),repeat=7)));ix={tuple(w):i for i,w in enumerate(F)}
def signature(W):
 A=F[W];d=np.count_nonzero(A[:,None]!=A[None,:],axis=2);bad=np.argwhere(np.triu((d<3)&(d>0),1))
 if len(bad)!=1:return None
 a,b=bad[0];q=tuple(np.bincount(d[np.triu_indices(100,1)],minlength=8))
 # Exact invariant only, not a complete isomorphism test; we select diverse pilots.
 r=tuple(sorted(tuple(np.bincount(d[j],minlength=8)) for j in (a,b)))
 return(q,r)
old=json.load(open('/tmp/a373-near100-witnesses.json'));old={signature(w) for w in old};M={}
for f in glob.glob('/tmp/a373-hole-tabu-*-near-*.txt'):
 W=[ix[tuple(map(int,w))] for w in Path(f).read_text().split()];assert len(W)==len(set(W))==100
 sig=signature(W)
 if sig is None or sig in old:continue
 M.setdefault(sig,(f,W))
print('new signature pilots',len(M),flush=True)
A=list(M.values());json.dump([dict(file=f,words=W) for f,W in A],open('/tmp/a373-hole-tabu-repair-pilots.json','w'))
for r in range(int(sys.argv[1]),int(sys.argv[2])+1):
 for i,(f,W) in enumerate(A):
  if i<10 and r<=6:continue
  s=time.monotonic();p=subprocess.run(['/tmp/a373-defect-clique-fast',str(r),'5'],input=' '.join(map(str,W))+'\n',text=True,capture_output=True)
  z=p.stdout.strip();print(i,r,z,'total',round(time.monotonic()-s,4),flush=True)
  if 'WORDS' in z:
   line=z.splitlines()[0];Q=F[list(map(int,line.split('WORDS ')[1].split()))];assert len(Q)==100 and np.min(np.count_nonzero(Q[:,None]!=Q[None,:],axis=2)+100*np.eye(100))>=3
   Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in Q)+'\n');print('ANSWER independently verified',flush=True);sys.exit(0)
