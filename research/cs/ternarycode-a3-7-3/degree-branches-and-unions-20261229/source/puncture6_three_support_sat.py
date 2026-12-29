"""Exact arbitrary-color 100-word lift inside a union of two 99-tail
supports. No fixed input labels, choose any 100 tails from the union.
"""
import sys,json,subprocess,time
from itertools import product,combinations
from pathlib import Path
import numpy as np
from cnf_counter import CNF
F=np.array(list(product(range(3),repeat=6)),dtype=np.int8);N=len(F)
D=np.count_nonzero(F[:,None,:]!=F[None,:,:],axis=-1)
L=[list(map(int,l.split())) for l in open('/tmp/a373-puncture6-three-support-ranked.txt')]
cad='/tmp/a373-cadical-build/cadical-rel-2.1.2/build/cadical';trim='/tmp/drat-trim/drat-trim'
R=[];t0=time.monotonic()
for i in range(int(sys.argv[1]),int(sys.argv[2])):
 m=L[i][2];U=sorted(L[i][5:]);n=len(U);assert n==99+m
 C=CNF(n);X={x:j+1 for j,x in enumerate(U)}
 Y={x:[C.var() for _ in range(3)] for x in U}
 for x in U:
  C.add(-X[x],*Y[x])
  for y in Y[x]:C.add(-y,X[x])
  for a,b in combinations(Y[x],2):C.add(-a,-b)
 for a,b in combinations(U,2):
  if D[a,b]<2:C.add(-X[a],-X[b])
  elif D[a,b]==2:
   for c in range(3):C.add(-Y[a][c],-Y[b][c])
 for z in range(N):
  q=[X[x] for x in U if D[z,x]<=1]
  if len(q)>3:C.atmost(q,3)
 C.exact([-X[x] for x in U],n-100)
 # Color permutation symmetry: if first tail selected, may set its label0.
 C.add(-X[U[0]],Y[U[0]][0])
 fn=f'/tmp/a373-puncture6-three-union-{i}.cnf';pf=fn+'.drat';C.dump(fn);t=time.monotonic()
 r=subprocess.run([cad,'-t',sys.argv[3],fn,pf],text=True,capture_output=True)
 Path(fn+'.out').write_text(r.stdout+r.stderr)
 ok=False
 if r.returncode==10:
  model={int(z) for l in r.stdout.splitlines() if l.startswith('v ') for z in l[2:].split() if int(z)>0}
  W=[tuple(F[x])+(c,) for x in U for c in range(3) if Y[x][c] in model]
  assert len(W)==len(set(W))==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(W,2))
  Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',i,flush=True);break
 if r.returncode==20:
  try:
   v=subprocess.run([trim,fn,pf],capture_output=True,text=True,timeout=15);ok='VERIFIED' in v.stdout
  except subprocess.TimeoutExpired:pass
 R.append(dict(i=i,n=n,matching_slack=L[i][3],status=r.returncode,verified=ok,time=time.monotonic()-t))
 print(i,'n',n,'slack',L[i][3],'status',r.returncode,'verified',ok,'sec',round(time.monotonic()-t,3),flush=True)
 json.dump(R,open(f'/tmp/a373-puncture6-three-union-check-{sys.argv[1]}.json','w'))
print('END elapsed',time.monotonic()-t0,flush=True)
