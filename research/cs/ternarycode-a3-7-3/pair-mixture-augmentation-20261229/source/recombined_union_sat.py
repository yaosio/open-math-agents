"""Actual 100-code search within union of verified parents. Use near-code
phase hints, ordinary packing and globally attributed marginal cuts.
Only positive witness verified; a cap does not exclude the union."""
from itertools import product,combinations
from pathlib import Path
import json,time,subprocess,sys,numpy as np
from cnf_counter import CNF
from binary_count import binsum,exact
from lyons_global_cuts import apply
F=list(product(range(3),repeat=7))
P=[set(w) for w in json.load(open('/tmp/a373-recombined-99-codes.json'))]
V=sorted(set.union(*P));W=np.array([F[i] for i in V]);D=np.count_nonzero(W[:,None]!=W[None,:],axis=2)
C=CNF(0);X={i:C.var() for i in V};exact(C,binsum(C,list(X.values())),100)
for i,j in zip(*np.nonzero(np.triu(D<3,1))):C.add(-X[V[i]],-X[V[j]])
mode=sys.argv[1];lim=int(sys.argv[2]);num=int(sys.argv[3])
if mode!='none':apply(C,{F[i]:x for i,x in X.items()},pair=mode=='full')
f=Path('/tmp/a373-recombined-union-'+mode+'.cnf');C.dump(f)
print('union',len(V),'parents',len(P),'vars',C.n,'clauses',len(C.C),flush=True)
dummy=Path('/tmp/a373-recombined-union-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n');sl=f.with_suffix('.slots');sl.write_text(' '.join(map(str,X.values()))+'\n')
p=subprocess.Popen(['/tmp/a373-incremental-phase',str(dummy),str(f),str(sl)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
import random
rng=random.Random(20261229);order=list(range(len(P)));rng.shuffle(order)
for i in order[:num]:
 A=P[i];arr=[x if w in A else -x for w,x in X.items()]
 p.stdin.write('P S '+str(len(arr))+' '+' '.join(map(str,arr))+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
 t=time.monotonic();p.stdin.write(f'S {lim} 0\n');p.stdin.flush();rc,*ret=map(int,p.stdout.readline().split());print(i,rc,time.monotonic()-t,flush=True)
 if rc==10:
  S=set(ret);A=[F[w] for w,x in X.items() if x in S];assert len(A)==100 and all(sum(x!=y for x,y in zip(a,b))>=3 for a,b in combinations(A,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER verified',flush=True);break
 if rc==20:print('UNSAT needs independent proof',flush=True);break
p.stdin.write('Q\n');p.stdin.flush();p.wait()
