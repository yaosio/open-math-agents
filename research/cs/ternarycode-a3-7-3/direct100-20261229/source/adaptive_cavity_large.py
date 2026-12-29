"""Direct 100-word construction via blocker-guided exact large neighborhoods."""
from direct_ternary_packing import F,ix,ball
from cnf_counter import CNF
from collections import Counter,defaultdict
from itertools import combinations
from pathlib import Path
import numpy as np,tarfile,sys,time,subprocess,json,random
B=[[ix[z] for z in ball(w)] for w in F]
def prep(W):
 P=[ix[w] for w in W];pm=set(P);D=np.count_nonzero(np.array(F)[:,None,:]!=np.array(W)[None,:,:],axis=2)
 groups=defaultdict(list)
 for i in range(2187):
  if i in pm:continue
  a=sum(1<<int(k) for k in np.flatnonzero(D[i]<3));assert a;groups[a].append(i)
 keys=list(groups);Lo=np.array([x&((1<<64)-1) for x in keys],dtype=np.uint64);Hi=np.array([x>>64 for x in keys],dtype=np.uint64);wt=np.array([len(groups[x]) for x in keys])
 return P,groups,keys,Lo,Hi,wt
def cavity(data,k,rng):
 P,G,keys,L,H,wt=data;t0=time.monotonic();start=rng.randrange(len(keys));D=keys[start]
 while D.bit_count()<k:
  lo=np.uint64(D&((1<<64)-1));hi=np.uint64(D>>64);rest=k-D.bit_count()
  V=[i for i,x in enumerate(keys) if (x&~D) and (x&~D).bit_count()<=rest and (x&D)]
  if not V:V=[i for i,x in enumerate(keys) if (x&~D) and (x&~D).bit_count()<=rest]
  if not V:break
  old=int(wt[((L&~lo)==0)&((H&~hi)==0)].sum())
  # Score the entire new blocker union, not only individual candidate gain.
  best=None
  for off in range(0,len(V),256):
   iv=np.array(V[off:off+256]);l=L[iv]|lo;h=H[iv]|hi
   count=((((L[None,:]&~l[:,None])==0)&((H[None,:]&~h[:,None])==0))*wt[None,:]).sum(axis=1)
   for i,n in zip(iv,count):
    q=keys[int(i)]&~D;cost=q.bit_count()
    score=(n-old)/cost+0.015*n+0.6*rng.random()
    if best is None or score>best[0]:best=score,int(i)
  D|=keys[best[1]]
 if D.bit_count()<k:
  D|=sum(1<<i for i in rng.sample([i for i in range(99) if not D>>i&1],k-D.bit_count()))
 U=[i for m,ss in G.items() if m&D==m for i in ss];removed=[P[i] for i in range(99) if D>>i&1];Q=sorted(U+removed)
 return D,Q,len(U),time.monotonic()-t0
def cover(Q):
 # A greedy covering by actual radius-one balls gives a certified independent-set upper bound.
 G=defaultdict(set)
 for x in Q:
  for z in B[x]:G[z].add(x)
 R=set(Q);n=0
 while R:
  q=max(G.values(),key=lambda q:len(q&R))&R;assert q;R-=q;n+=1
 return n
def solve(data,D,Q,cad,trim,lim,tag):
 P,*_=data;k=D.bit_count();C=CNF(0);X={x:C.var() for x in Q};C.exact_groups([[v] for v in X.values()],k+1);G=defaultdict(list)
 for x in Q:
  for z in B[x]:G[z].append(X[x])
 cl=set()
 for r in G.values():cl.update(tuple(sorted((-x,-y))) for x,y in combinations(r,2))
 for q in cl:C.add(*q)
 f=Path(f'/tmp/a373-adaptive-large-{tag}.cnf');C.dump(f);r=f.with_suffix('.drat');o=f.with_suffix('.out');v=f.with_suffix('.verify');t=time.monotonic()
 with o.open('w') as out:rc=subprocess.run([cad,'-q','-t',str(lim),str(f),str(r)],stdout=out).returncode
 sec=time.monotonic()-t;ok=False
 if rc==10:
  M={int(z) for l in o.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};W=[F[x] for i,x in enumerate(P) if not D>>i&1]+[F[x] for x,y in X.items() if y in M]
  assert len(W)==100 and len(set(W))==100 and all(sum(a!=b for a,b in zip(u,v))>=3 for u,v in combinations(W,2));Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in W)+'\n');print('ANSWER verified',flush=True)
 elif rc==20:
  with v.open('w') as out:subprocess.run([trim,str(f),str(r)],stdout=out,stderr=subprocess.STDOUT)
  assert 's VERIFIED' in v.read_text();ok=True
 return rc,ok,sec,len(C.C)
if __name__=='__main__':
 cad=sys.argv[1];trim=sys.argv[2];lim=int(sys.argv[3]);num=int(sys.argv[4]);rng=random.Random(20261229);R=[];cavs=[];data={}
 with tarfile.open('/tmp/a373-dec25.tar.gz') as tar:
  for name in ['orbseed-1.txt','orbseed-2.txt','orbseed-3.txt']:
   W=[tuple(map(int,l)) for l in tar.extractfile(name).read().decode().splitlines() if len(l)==7];Z=prep(W);data[name]=Z
   for k in [36,44,52,60]:
    for _ in range(2):
     D,Q,out,sec=cavity(Z,k,rng);u=cover(Q);cavs.append((u-k,out/k,name,D,Q,sec));print('candidate',name,k,'outside',out,'pool',len(Q),'cover',u,'prep',round(sec,3),flush=True)
 for i,(slack,ratio,name,D,Q,sec) in enumerate(sorted(cavs,key=lambda r:(r[0],r[1]),reverse=True)[:num]):
  k=D.bit_count()
  if slack<1:continue
  rc,ok,t,ncl=solve(data[name],D,Q,cad,trim,lim,str(i));print('solve',name,k,'pool',len(Q),'upper slack',slack,'status',rc,ok,'sec',round(t,3),flush=True)
  R.append(dict(seed=name,D=D,pool=Q,cover=k+slack,status=rc,verified=ok,sec=t,clauses=ncl));json.dump(R,open('/tmp/a373-adaptive-large-cavity-manifest.json','w'),indent=2)
  if rc==10:break
