"""Actual 100-word constructive search joining global syndrome rules.
Scope: fix one low-support H of a known 99 seed; require exactly eight
syndromes, all the original seed syndromes, and high seed overlap.
Use every eligible low-support H of that seed, not just the chosen H.
Supports and overlap constrain this subfamily only; positive witnesses
are directly verified. External Lyons bounds are used for constructive search."""
from pathlib import Path
from itertools import product,combinations
from collections import defaultdict
import numpy as np,time,subprocess,sys
from cnf_counter import CNF
from binary_count import binsum,exact,ge,le
from lyons_global_cuts import apply
F=list(product(range(3),repeat=7));W=np.array(F);enc=np.array([9,3,1])
def synd(r):return W@np.array([list(map(int,w)) for w in r]).T%3@enc
def build(seed,overlap,mode):
 S={tuple(map(int,x)) for x in Path(f'/tmp/a373-fiber-seed-orbseed-{seed}.txt').read_text().split()};assert len(S)==99
 M=[]
 for l in Path('/tmp/a373-syndrome-support-scan-low7.log').read_text().splitlines():
  q=l.split()
  if len(q)==8 and q[0]=='support7' and int(q[2])==seed-2:M.append((q[3:6],int(q[7])))
 assert len(M)==(32 if seed==2 else 26)
 r,m=min(M,key=lambda t:t[1].bit_count());assert m.bit_count()==seed+4
 C=CNF(0);X={w:C.var() for w in F};exact(C,binsum(C,list(X.values())),100)
 ge(C,binsum(C,[X[w] for w in S]),overlap)
 # Generate all distance-one/two conflict edges once, via actual coordinate edits.
 for wi,w in enumerate(F):
  for k in (1,2):
   for I in combinations(range(7),k):
    for values in product(*[[v for v in range(3) if v!=w[i]] for i in I]):
     u=list(w)
     for i,v in zip(I,values):u[i]=v
     u=tuple(u)
     if u>w:C.add(-X[w],-X[u])
 for rows,mask in M:
  sy=synd(rows);G=[]
  for a in range(27):
   gate=C.var();G.append(gate);P=[X[F[i]] for i in np.flatnonzero(sy==a)]
   C.add(-gate,*P)
   for p in P:C.add(-p,gate)
  if rows==r:
   exact(C,binsum(C,G),8)
   for a,g in enumerate(G):
    if mask>>a&1:C.add(g)
  else:ge(C,binsum(C,G),8)
 # Seed full fiber exclusion already independently verified (<=9 replacements for seed2, <=8 for seed3).
 groups=defaultdict(list)
 for w in S:groups[w[3:]].append(w)
 A=[]
 for g in groups.values():
  assert len(g)==3;q=C.var();A.append(q);C.add(q,*[-X[w] for w in g])
  for w in g:C.add(-q,X[w])
 le(C,binsum(C,A),23 if seed==2 else 24)
 if mode!='none':apply(C,X,pair=mode.startswith('full'))
 if mode.endswith('parity'):
  from hole_parity_cuts import apply_holes
  apply_holes(C,X,687)
 f=Path(f'/tmp/a373-near-seed-syndrome-{seed}-{overlap}-{mode}.cnf');C.dump(f)
 print('seed',seed,'overlap',overlap,'low H',len(M),'vars',C.n,'clauses',len(C.C),flush=True);return f,C,X
if __name__=='__main__':
 seed,overlap,mode,lim,cad=sys.argv[1:];seed,overlap,lim=map(int,(seed,overlap,lim));f,C,X=build(seed,overlap,mode);out=f.with_suffix('.out');t=time.monotonic()
 # For exploratory SAT caps, no DRAT stream; rerun with proof only on exact UNSAT.
 with out.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f)],stdout=z).returncode
 print('rc',rc,'seconds',time.monotonic()-t,flush=True)
 if rc==10:
  M={int(v) for l in out.read_text().splitlines() if l.startswith('v ') for v in l.split()[1:] if int(v)>0};A=[w for w,x in X.items() if x in M]
  assert len(A)==100 and all(sum(x!=y for x,y in zip(a,b))>=3 for a,b in combinations(A,2))
  Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER VERIFIED',flush=True)
