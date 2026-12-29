"""Exact unbounded shell-only augmentations of known 99 codes.
For a fixed retained center, allow arbitrary removals and additions from all 280
distance3 neighbors of that center. This is a structural neighborhood, not global search.
"""
from itertools import product,combinations
import numpy as np,tarfile,json,sys,time,subprocess
from pathlib import Path
from cnf_counter import CNF
from binary_count import binsum,ge
def build(W,center,goal=100,preferdegree=False):
 R=(W-W[center])%3;old=[tuple(w) for w in R];S=set(old);P=[w for w in product(range(3),repeat=7) if sum(x!=0 for x in w)==3 and w not in S];C=CNF(0)
 K={w:C.var() for w in old};X={w:C.var() for w in P};C.add(K[(0,)*7]);ge(C,binsum(C,list(K.values())+list(X.values())),goal)
 if preferdegree:
  initial=sum(sum(x!=0 for x in w)==3 for w in old);ge(C,binsum(C,[K[w] for w in old if sum(x!=0 for x in w)==3]+list(X.values())),initial+1)
 U=np.array(P,dtype=np.int8);V=np.array(old,dtype=np.int8)
 d=np.count_nonzero(U[:,None,:]!=V[None,:,:],axis=2)
 for i,j in np.argwhere(d<3):C.add(-X[P[i]],-K[old[j]])
 d=np.count_nonzero(U[:,None,:]!=U[None,:,:],axis=2)
 for i,j in np.argwhere(np.triu(d<3,1)):C.add(-X[P[i]],-X[P[j]])
 return C,K,X
def readw():
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  for name in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
   W=np.array([list(map(int,l)) for l in tar.extractfile(name).read().decode().splitlines() if len(l)==7],dtype=int)
   D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2);deg=np.sum(D==3,axis=1)
   yield name,W,deg
def canonical(W,center):
 # Coordinate/sign isometries of rooted code, exact canon via rare shell counts then full perm of ties.
 # We do not assert completeness in this pilot; use one center per local distance profile.
 d=np.count_nonzero(W!=W[center],axis=1);return tuple(np.bincount(d,minlength=8))
if __name__=='__main__':
 cad,trim,lim,mode=sys.argv[1:5];lim=int(lim);degree=mode=='degree';results=[];t0=time.monotonic()
 for name,W,deg in readw():
  seen=set()
  for center in np.argsort(-deg):
   q=canonical(W,center)
   if q in seen:continue
   seen.add(q)
   if len(seen)>10:break
   C,K,X=build(W,int(center),99 if degree else 100,degree);f=Path(f'/tmp/a373-shell-augment-{mode}-{name}-{center}.cnf');C.dump(f);o=f.with_suffix('.out');pr=f.with_suffix('.drat');v=f.with_suffix('.verify');t=time.monotonic()
   with o.open('w') as z:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(pr)],stdout=z).returncode
   if rc==20:
    with v.open('w') as z:subprocess.run([trim,str(f),str(pr)],stdout=z,stderr=subprocess.STDOUT)
    assert 's VERIFIED' in v.read_text()
   if rc==10:
    vals={int(x) for l in o.read_text().splitlines() if l.startswith('v ') for x in l.split()[1:] if int(x)>0};A=[w for w,x in K.items() if x in vals]+[w for w,x in X.items() if x in vals]
    assert len(A)>=99 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(A,2));d=sum(sum(x!=0 for x in w)==3 for w in A)
    print('FOUND',len(A),'degree',d,'old',int(deg[center]),flush=True)
    if len(A)>=100:
     Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A[:100])+'\n');sys.exit(0)
    Path(f'/tmp/a373-shell-augment-{mode}-near-{name}-{center}.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n')
   results.append(dict(seed=name,center=int(center),degree=int(deg[center]),rc=rc,vars=C.n,clauses=len(C.C),verified=rc==20))
   print(name,int(center),int(deg[center]),rc,time.monotonic()-t,flush=True);json.dump(results,open(f'/tmp/a373-shell-augment-{mode}-manifest.json','w'))
 print('total',len(results),'elapsed',time.monotonic()-t0)
