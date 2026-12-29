"""Retain 98 of 99 five-coordinate projections; recolor all two-coordinate suffixes and add two unused projections."""
from pathlib import Path
from itertools import product,combinations
import numpy as np,tarfile,sys,subprocess,time,json
from cnf_counter import CNF
F=list(product(range(3),repeat=5));ix={w:i for i,w in enumerate(F)}
def build(W,coords,k,fn):
 P={ix[tuple(w[i] for i in range(7) if i not in coords)] for w in W};assert len(P)==99
 C=CNF(0);X=[C.var() for _ in F];Y=[[[C.var() for i in range(3)] for j in range(2)] for w in F]
 C.exact([-X[i] for i in sorted(P)],k);C.exact([X[i] for i in range(243) if i not in P],k+1)
 for i in range(243):
  for row in Y[i]:
   C.add(-X[i],*row)
   for a in row:C.add(-a,X[i])
   for a,b in combinations(row,2):C.add(-a,-b)
 # Exact capacity of a projected radius-one ball: all selected points use distinct
 # suffix pairs; if the center is selected, its neighbors can only use four
 # pairs differing in both coordinates, and those pairs are mutually distinct.
 for i in range(243):
  nn=[X[j] for j in range(243) if sum(a!=b for a,b in zip(F[i],F[j]))==1]
  C.atmost(nn+[X[i]],9)
  C.add(-X[i],-C.count(nn,5))
 if k==1:
  from projected_ball_prune import prune
  count,allowed,hist=prune(P)
  for (x,y),ok in allowed.items():C.add(-X[x],-X[y],*[-X[i] for i in ok])
 # A projected ball has distinct suffix pairs, so any fixed first or second
 # erased color occurs at most three times. For selected center, no neighbor
 # may use either center color; each other color has only two complementary
 # pairs available. These cardinalities are implied but strengthen propagation.
 for i in range(243):
  ni=[j for j in range(243) if sum(a!=b for a,b in zip(F[i],F[j]))==1]
  for c in range(2):
   for t in range(3):
    nn=[Y[j][c][t] for j in ni]
    C.add(-X[i],-C.count(nn,3))
    C.atmost(nn+[Y[i][c][t]],3)
 edges=[]
 for i,j in combinations(range(243),2):
  d=sum(a!=b for a,b in zip(F[i],F[j]))
  if d==1:
   if i in P and j in P:edges.append((i,j))
   for c in range(2):
    for t in range(3):C.add(-Y[i][c][t],-Y[j][c][t])
  elif d==2:
   for a,b in product(range(3),repeat=2):C.add(-Y[i][0][a],-Y[j][0][a],-Y[i][1][b],-Y[j][1][b])
 # Greedy choose k+1 disjoint old distance-one edges. At least one survives. First surviving edge is 00/11.
 ee=[];seen=set()
 for i,j in edges:
  if i in seen or j in seen:continue
  ee.append((i,j));seen.update((i,j))
  if len(ee)==k+1:break
 if len(ee)==k+1:
  prev=[]
  for i,j in ee:
   g=C.var()
   C.add(-g,X[i]);C.add(-g,X[j]);C.add(g,-X[i],-X[j])
   for c in range(2):C.add(*prev,-g,Y[i][c][0]);C.add(*prev,-g,Y[j][c][1])
   prev.append(g)
 C.dump(fn);return C.n,len(C.C),X,Y
if __name__=='__main__':
 cad=sys.argv[1];trim=sys.argv[2];lim=int(sys.argv[3]);k=int(sys.argv[4]);N=int(sys.argv[5])
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:seeds=[(n,[tuple(map(int,l)) for l in tar.extractfile(n).read().decode().splitlines() if len(l)==7]) for n in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']]
 rows=[]
 for name,W in seeds:
  for coords in list(combinations(range(7),2))[:N]:
   tag=name.split('.')[0]+'-'+''.join(map(str,coords));f=Path(f'/tmp/a373-projection2-colorcap-swap{k}-{tag}.cnf');pr=f.with_suffix('.drat');out=f.with_suffix('.out');v=f.with_suffix('.verify')
   t=time.monotonic();nv,ncl,X,Y=build(W,coords,k,f);bt=time.monotonic()-t;t=time.monotonic()
   with out.open('w') as o:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(pr)],stdout=o).returncode
   st=time.monotonic()-t;verified=False
   if rc==10:
    M={int(x) for l in out.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if x!='0'}
    outwords=[]
    for i,p in enumerate(F):
     if X[i] not in M:continue
     s=[next(t for t in range(3) if Y[i][j][t] in M) for j in range(2)];w=[0]*7
     for j,z in zip(coords,s):w[j]=z
     for j,z in zip([j for j in range(7) if j not in coords],p):w[j]=z
     outwords.append(w)
    assert len(outwords)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(outwords,2))
    Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in outwords)+'\n');print('ANSWER verified!',flush=True);sys.exit(0)
   elif rc==20:
    with v.open('w') as o:subprocess.run([trim,str(f),str(pr)],stdout=o,stderr=subprocess.STDOUT)
    verified='s VERIFIED' in v.read_text();assert verified
   rows.append(dict(seed=name,coords=coords,k=k,vars=nv,clauses=ncl,status=rc,verified=verified,build=bt,seconds=st))
   print(tag,k,nv,ncl,rc,verified,round(bt,3),round(st,3),flush=True)
   json.dump(rows,open(f'/tmp/a373-projection2-colorcap-swap{k}-manifest.json','w'),indent=2)
