# Reuse exact saturated residual LP duals for r1/p29/q13..15, a=0.
# If residual minority column size k=10-e, split endpoints cost
# at least e(e+1), agreement saves at most 2e, exactly3 agreements.
# Thus for v=0..3 sum(e(e+1)-2 max(e-v,0)) <= 8+6v.
from pathlib import Path
import numpy as np,json,sys,time
from itertools import combinations
g=Path(sys.argv[1]).read_bytes().splitlines();pat=Path(sys.argv[2]);folder=Path(sys.argv[3]);tag=sys.argv[4];lim=len(g)
cert={}
for f in folder.glob('column-lp-certs-t10-r1-p29-q15-chunk-*.json'):
 for i,e,m in json.loads(f.read_text()):
  if i<lim:cert[i]=e
out=[];op=[];stime=time.time();tested=0
for raw in pat.read_text().splitlines():
 idx,nn,*W=map(int,raw.split());assert nn==len(W) and idx<len(g)
 if idx not in cert:op.append(idx);continue
 l=g[idx];n=l[0]-63;adj=[set()for _ in range(n)];k=0
 for j in range(1,n):
  for i in range(j):
   if (l[1+k//6]-63)>>(5-k%6)&1:adj[i].add(j);adj[j].add(i)
   k+=1
 pair=list(combinations(range(n),2));W=np.array(W,dtype=np.int64);score=np.zeros(nn,dtype=np.int64);rhs=0;total=0
 coeff=[(a,c) for a,c in cert[idx] if a<2*len(pair)]
 for a,c in coeff:
  assert c>=0;total+=c;assert total<10**15
  i,j=pair[a//2];lo=16 if j in adj[i] else 10;hi=lo if j in adj[i] or adj[i]&adj[j] else 14
  d=((W>>i)^(W>>j))&1
  if a%2:score-=c*d;rhs-=c*lo
  else:score+=c*d;rhs+=c*hi
 E=np.array([10-min(int(w).bit_count(),21-int(w).bit_count()) for w in W],dtype=np.int64)
 best=(21*int(score.min())-rhs,0,0)
 for v in range(4):
  D=E*(E+1)-2*np.maximum(E-v,0);budget=8+6*v
  mins=[(int(d),int(score[D==d].min())) for d in np.unique(D)]
  lambdas={0}
  for (d,a),(e,b) in combinations(mins,2):
   if e!=d:
    u=(a-b)//(e-d)
    if u>=0:lambdas.update((u,u+1))
  gap,la=max((21*min(a+d*x for d,a in mins)-rhs-budget*x,x) for x in lambdas)
  best=max(best,(gap,la,v))
 gap,la,v=best
 if gap>0:out.append([idx,coeff+([[2*len(pair)+v,la]] if la else []),gap])
 else:op.append(idx)
 tested+=1
print('REUSED',len(out),'open',len(op),'tested',tested,'seconds',round(time.time()-stime,3),flush=True)
Path(f'a21-binary-code/experiments/column-lp-certs-{tag}.json').write_text(json.dumps(out));Path(f'a21-binary-code/experiments/column-lp-open-{tag}.json').write_text(json.dumps(op))
