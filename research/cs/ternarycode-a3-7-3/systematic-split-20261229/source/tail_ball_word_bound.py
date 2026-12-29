"""Rigorous full-word count upper via disjoint perfect tail balls and exact axis-pair maxima."""
from tail_star_profile_atlas import P,D,R as SUBSETS
from tail_ball_count import bad,conv
from itertools import combinations_with_replacement,permutations
from collections import Counter,defaultdict
from math import comb,factorial,prod,log10
import numpy as np,json,time
J=json.load(open('/tmp/a373-tail-star-atlas.json'))
def max_table(cap,n):
 center=[0,13,26][:n];A=[i for i in range(27) if all(D[i][j]>=2 for j in center)];m=len(A);pos={x:i for i,x in enumerate(A)};aset=set(A)
 opts={k:[q for v,q in SUBSETS[k] if set(q)<=aset] for k in range(cap+1)}
 T={};pop=None
 if n:
  N=1<<m;ids=np.arange(N,dtype=np.uint32);pop=np.unpackbits(ids.view(np.uint8)).reshape(N,32).sum(axis=1)
 for a,b in combinations_with_replacement(range(cap+1),2):
  Z=Counter()
  for q in opts[a]:
   for r in opts[b]:
    if all(D[i][j]>=2 for i in q for j in r):Z[sum(1<<pos[i] for i in q+r)]+=1
  total=sum(Z.values())
  M=[min(total,comb(k,a)*comb(k-a,b)) if k>=a+b else 0 for k in range(m+1)]
  if n:
   v=np.zeros(1<<m,dtype=np.int64)
   for q,z in Z.items():v[q]=z
   for i in range(m):
    v2=v.reshape(-1,2,1<<i);v2[:,1,:]+=v2[:,0,:] # subset sum: counts on U
   r=np.zeros(m+1,dtype=np.int64);np.maximum.at(r,pop,v);M=list(map(int,r))
   assert M[-1]==total
  T[a,b]=M
 return T,m
if __name__=='__main__':
 data={}
 for cap in (2,3):
  F=defaultdict(int);G=defaultdict(int);t0=time.monotonic()
  for n in range(cap+1):
   T,m=max_table(cap,n);cen=[1,27,108,36][n];t=time.monotonic()
   for q in combinations_with_replacement(list(combinations_with_replacement(range(cap+1),2)),4):
    if bad(q,J[str((cap,n))]['minimal']):continue
    best=None
    for seq in set(permutations(q)):
     rem=m;v=1
     for a,b in seq:v*=T[a,b][rem];rem-=a+b
     if best is None or v<best:best=v
    mult=factorial(4)//prod(factorial(v) for v in Counter(q).values())*2**sum(x!=y for x,y in q)
    k=n+sum(sum(a) for a in q);s=int(n==3)+sum(x==3 for a in q for x in a)
    F[k,s]+=best*mult*cen
    if n==cap:G[k,s]+=best*mult
   print('cap',cap,'center',n,'done',time.monotonic()-t,flush=True)
  R=G
  for _ in range(8):R=conv(R,F)
  V={t:v for (s,t),v in R.items() if s==100};total=sum(V.values())
  raw=comb(2001,98) if cap==2 else comb(1872,97)
  print('branch',cap,'full-word bound log10',log10(total),'reduction log10',log10(raw)-log10(total),'sec',time.monotonic()-t0,flush=True)
  print('by full',[(t,round(log10(v),3)) for t,v in sorted(V.items())],flush=True)
  data[cap]=dict(total=total,raw=raw,byfull=V)
 json.dump(data,open('/tmp/a373-tail-ball-word-bound.json','w'))
