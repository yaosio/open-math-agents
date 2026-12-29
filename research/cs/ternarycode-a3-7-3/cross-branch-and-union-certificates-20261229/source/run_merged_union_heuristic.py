import json,subprocess,time,itertools
from pathlib import Path
import numpy as np
P=[list(map(int,l.split())) for l in open('/tmp/a373-alignment-batch-parents.txt').read().splitlines()[1:]]
R=json.load(open('/tmp/a373-aligned-multi-union.json'));M=json.load(open('/tmp/a373-merged-aligned-union.json'))
F=np.array(list(itertools.product(range(3),repeat=7)),dtype=np.int8);D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=2)
for q in sorted(M,key=lambda r:r['n']):
 i=q['i'];U=q['words'];A=sorted(set(j for k in q['parents'] for j in R[k]['parents']))
 best=None
 for a in A:
  W=P[a];out=[w for w in U if w not in W];assert all(w in U for w in W)
  if not out:continue
  c=np.sum(D[np.ix_(out,W)]<3,axis=1);j=int(np.argmin(c));x=out[j]
  if best is None or c[j]<best[0]:best=(int(c[j]),a,x)
 assert best
 f=Path(f'/tmp/a373-merged-union-{i}.allowed');f.write_text(str(len(U))+'\n'+' '.join(map(str,U))+'\n');c,a,x=best
 t=time.monotonic();p=subprocess.run(['/tmp/a373-union-restricted-tabu',str(800+i),'15','35','100000000',str(f)],input=' '.join(map(str,P[a]+[x]))+'\n',text=True,capture_output=True);assert p.returncode==0,p.stderr
 print(i,'size',len(U),'initial',c,'final',p.stdout.strip().splitlines()[-1],'wall',round(time.monotonic()-t,3),flush=True)
 a=Path('/tmp/a373-union-heuristic-answer.txt')
 if a.exists():
  W=list(map(int,a.read_text().split()));assert len(set(W))==100 and np.all(D[np.ix_(W,W)]+np.eye(100)*3>=3)
  Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,F[w])) for w in W)+'\n');print('ANSWER verified',flush=True);break
