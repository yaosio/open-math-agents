"""Exact direct repair of a 100-word arrangement with exactly one conflicting pair."""
from direct_ternary_packing import F,ix
from cnf_counter import CNF
from binary_count import binsum,exact
from mixed_projection_extension import run
from itertools import combinations
import numpy as np,sys,json,time
from pathlib import Path
def model(W,r):
 sys.setrecursionlimit(10000)
 P=set(W);A=np.array([F[x] for x in W]);E=np.count_nonzero(A[:,None]!=A[None,:],axis=2);bad=[(i,j) for i,j in combinations(range(100),2) if E[i,j]<3];assert bad
 conflict={i for e in bad for i in e};D=np.count_nonzero(np.array(F)[:,None,:]!=A[None,:,:],axis=2)<3
 out=[i for i in range(2187) if i not in P and 0<D[i].sum()<=r];bm={i:set(map(int,np.flatnonzero(D[i]))) for i in out};orig=len(out);bm0={i:sum(1<<j for j in m) for i,m in bm.items()}
 cv=[sum(1<<j for j in q) for n in range(1,len(conflict)+1) for q in combinations(conflict,n) if all(a in q or b in q for a,b in bad)]
 @__import__('functools').lru_cache(None)
 def need(m):return m.bit_count()+min((v&~m).bit_count() for v in cv)
 out=[i for i in out if need(bm0[i])<=r]
 # Necessary partner rule for deletion-minimal repairs, except original defect endpoints.
 Z=np.array([F[x] for x in out]);dist=np.count_nonzero(Z[:,None]!=Z[None,:],axis=2);nn=[sum(1<<int(j) for j in np.flatnonzero(dist[i]>=3) if need(bm0[x]|bm0[out[j]])<=r) for i,x in enumerate(out)]
 G=[0]*100
 for i,x in enumerate(out):
  for d in bm[x]-conflict:G[d]|=1<<i
 live=(1<<len(out))-1;rounds=0
 while True:
  dead=0;q=live
  while q:
   b=q&-q;q-=b;i=b.bit_length()-1;v=nn[i]&live
   if any(not v&G[d] for d in bm[out[i]]-conflict):dead|=b
  if not dead:break
  live&=~dead;rounds+=1
 out=[x for i,x in enumerate(out) if live>>i&1]
 C=CNF(0);X=[C.var() for _ in range(100)];Y={x:C.var() for x in out};[C.add(X[i],X[j]) for i,j in bad];C.exact(X,r);C.exact(list(Y.values()),r)
 for x,y in Y.items():
  for d in bm[x]:C.add(-y,X[d])
 for i in range(100):
  if i not in conflict:C.add(-X[i],C.count([Y[x] for x in out if i in bm[x]],2))
 for x,y in combinations(out,2):
  if sum(a!=b for a,b in zip(F[x],F[y]))<3 or need(bm0[x]|bm0[y])>r:C.add(-Y[x],-Y[y])
 return C,X,Y,orig,len(out),rounds,tuple(sorted(conflict))
if __name__=='__main__':
 cad=sys.argv[1];trim=sys.argv[2];lim=int(sys.argv[3]);maxr=int(sys.argv[4]);data=json.load(open('/tmp/a373-aligned-new-near100.json'));R=[]
 for r in range(int(sys.argv[5]),maxr+1):
  for i,W in enumerate(data):
   t=time.monotonic();C,X,Y,n,k,rounds,conf=model(W,r);f=Path(f'../scratch-cache/aligned-defect-budget-{i}-r{r}.cnf');C.dump(f);rc,ok,sec,o=run(f,cad,trim,lim)
   print(i,r,'eligible',n,'kernel',k,'rounds',rounds,'rc',rc,ok,'sec',round(sec,4),'prep',round(time.monotonic()-t-sec,4),flush=True)
   if rc==10:
    M={int(z) for l in o.read_text().splitlines() if l.startswith('v ') for z in l.split()[1:] if z!='0'};A=[F[w] for j,w in enumerate(W) if X[j] not in M]+[F[w] for w,x in Y.items() if x in M]
    assert len(A)==100 and all(sum(a!=b for a,b in zip(x,y))>=3 for x,y in combinations(A,2))
    Path('/tmp/a373-ANSWER.txt').write_text('\n'.join(''.join(map(str,w)) for w in A)+'\n');print('ANSWER verified',flush=True);sys.exit(0)
   R.append(dict(i=i,r=r,eligible=n,kernel=k,rounds=rounds,status=rc,verified=ok,sec=sec));json.dump(R,open('/tmp/a373-aligned-defect-budget-manifest.json','w'),indent=2)
