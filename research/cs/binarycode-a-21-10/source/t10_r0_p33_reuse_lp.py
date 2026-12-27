# Extend exact balanced-column dual certificates to an unbalanced total
# deficit budget by optimizing one nonnegative integer multiplier.
# No optimizer; all scores and convex-hull breakpoints are exact.
from pathlib import Path
import numpy as np,json,sys,time
from itertools import combinations
g=Path(sys.argv[1]).read_bytes().splitlines()
pat=Path(sys.argv[2]);folder=Path(sys.argv[3]);tag=sys.argv[4];lim=len(g);budget=int(sys.argv[5])if len(sys.argv)>5 else 16
cert={}
for f in folder.glob('column-lp-certs-t10-r0-p33-q11-chunk-*.json'):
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
 for a,c in cert[idx]:
  assert c>=0;total+=c;assert total<10**15
  i,j=pair[a//2];lo=16 if j in adj[i] else 10;hi=lo if j in adj[i] or adj[i]&adj[j] else 14
  d=((W>>i)^(W>>j))&1
  if a%2:score-=c*d;rhs-=c*lo
  else:score+=c*d;rhs+=c*hi
 D=np.array([n//2*(n-n//2)-int(w).bit_count()*(n-int(w).bit_count()) for w in W],dtype=np.int64)
 mins=[(int(d),int(score[D==d].min())) for d in np.unique(D)]
 lambdas={0}
 for (d,a),(e,b) in combinations(mins,2):
  if e!=d:
   u=(a-b)//(e-d)
   if u>=0:lambdas.update((u,u+1))
 gap,la=max((21*min(a+d*x for d,a in mins)-rhs-budget*x,x) for x in lambdas)
 if gap>0:
  e=cert[idx]+([[2*len(pair),la]] if la else [])
  out.append([idx,e,gap])
 else:op.append(idx)
 tested+=1
print('REUSED',len(out),'open',len(op),'tested',tested,'seconds',round(time.time()-stime,3),flush=True)
Path(f'a21-binary-code/experiments/column-lp-certs-{tag}.json').write_text(json.dumps(out));Path(f'a21-binary-code/experiments/column-lp-open-{tag}.json').write_text(json.dumps(op))
