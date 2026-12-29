"""Exact size34 search in a fixed-free-coordinate length6 slice of each
support6 five-syndrome pool. If all free slices <=33, length7 100 impossible.
Low-size-section bounds from verified p28..30 atlas are direct SAT cuts."""
from itertools import product,combinations
from pathlib import Path
import numpy as np,json,subprocess,time,sys
from cnf_counter import CNF
from binary_count import binsum,exact,le,ge
F=list(product(range(3),repeat=3));P=sorted({tuple(x*next(y for y in v if y)%3 for x in v) for v in F if any(v)})
S={148:(0,4,5,7,9,11,12),149:(0,4,5,8,9,10,12),164:(2,4,5,7,9,11,12),166:(2,4,5,8,9,10,12),167:(2,4,6,8,9,10,11),168:(2,5,6,7,9,10,11)}
T0={(0,0,0),(0,1,0),(0,0,1),(0,1,1),(1,0,0)}
W=list(product(range(3),repeat=6))
def hd(a,b):return sum(x!=y for x,y in zip(a,b))
def build(i):
 H=np.array([P[j] for j in S[i]]).T;free=int(np.flatnonzero(H[0]==0)[0]);T=np.delete(H,free,axis=1);assert np.linalg.matrix_rank(T)>=3 # exact rank also checked via image
 assert len({tuple(np.array(w)@T.T%3) for w in W})==27
 V=[w for w in W if tuple(np.array(w)@T.T%3) in T0];assert len(V)==135
 Plane=[w for w in V if sum(w)%3==0];Out=[w for w in V if sum(w)%3==1];assert len(Plane)==108 and len(Out)==27
 C=CNF(0);X={w:C.var() for w in V};exact(C,binsum(C,list(X.values())),34)
 # any 34-code has at most27 plane words (exact p28..30 catalog), at least7 outliers.
 le(C,binsum(C,[X[w] for w in Plane]),27);ge(C,binsum(C,[X[w] for w in Out]),7)
 for a,b in combinations(V,2):
  if hd(a,b)<3:C.add(-X[a],-X[b])
 # each plane shortened pool <=10; ordinary A3(5,3)<=18 for whole.
 for k in range(6):
  for a in range(3):
   Q=[X[w] for w in Plane if w[k]==a];le(C,binsum(C,Q),10)
   Q=[X[w] for w in V if w[k]==a];le(C,binsum(C,Q),18)
 # kernel translations along zero-free coordinate: symmetry within tail kernel.
 # outliers needed, choose one fixed outlier word by this transitive subgroup.
 C.add(X[min(Out)])
 f=Path(f'/tmp/a373-coset-five-support6-slice-{i}.cnf');C.dump(f);return f,C,X,V
if __name__=='__main__':
 cad,trim,lim=sys.argv[1:4];lim=int(lim);log=[]
 for i in S:
  f,C,X,V=build(i);pr=f.with_suffix('.drat');o=f.with_suffix('.out');t=time.monotonic()
  with o.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(pr)],stdout=z).returncode
  ok=False
  if rc==20:
   r=subprocess.run([trim,str(f),str(pr)],capture_output=True,text=True);ok='s VERIFIED' in r.stdout;assert ok
  if rc==10:
   M={int(v) for l in o.read_text().splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0};S0=[w for w in V if X[w] in M];assert len(S0)==34 and all(hd(a,b)>=3 for a,b in combinations(S0,2))
  log.append(dict(i=i,rc=rc,verified=ok,words=[''.join(map(str,w)) for w in S0] if rc==10 else None,sec=time.monotonic()-t));print(log[-1],flush=True)
  json.dump(log,open('/tmp/a373-coset-five-support6-slice-results.json','w'))
