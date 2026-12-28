"""Global certificate pruning: refutations can reuse any other selected valid row, not just the locally chosen dependency. Lower each row to the exact maximum requirement of its surviving parents."""
from pathlib import Path
import json,sys,collections,time,random
from functools import lru_cache
from frontier import upper
from range_shared import cheap as cheap_g
LO,HI=map(int,sys.argv[1:3]);K=2*HI-1;E=upper(K);mode=sys.argv[3] if len(sys.argv)>3 else 'g';B=int(mode[1:]) if mode.startswith('p') else None
if B:
 D=json.load(open(f'intcomplexity/periodic-27-{B}.json'));S=D['small'];C=D['C']
 def cheap(m,k):
  if cheap_g(E,m,k):return True
  if k<B:return S[k][m%27]<m
  q,j=divmod(k-B,3);return C[j][m%27]*3**q<m
 src=f'intcomplexity/rows-periodic-{B}-{LO}-{HI}.json'
else:
 def cheap(m,k):return cheap_g(E,m,k)
 src=f'intcomplexity/rows-{LO}-{HI}.json'
R={r['m']:r for r in json.load(open(src))};roots={2**n:2*n-1 for n in range(LO,HI+1)}
@lru_cache(None)
def base(n):
 l,h=0,K+1
 while h-l>1:
  q=(l+h)//2
  if cheap(n,q):l=q
  else:h=q
 return l
pairs={m:[(a[0],b[0]) for a,b in zip(r['direct'][::2],r['direct'][1::2])] for m,r in R.items()};addct={m:min(m-1,E[r['c']-1]) for m,r in R.items()};uses=collections.defaultdict(list)
for m,P in pairs.items():
 for x,y in P:
  assert x<m and y<m
  if x in R:uses[x].append((m,y))
  if y in R:uses[y].append((m,x))
initial={m:r['k'] for m,r in R.items()};V=dict(initial)
def get(n):return V.get(n,base(n))
assert all(get(x)+get(y)+1>=k for m,k in V.items() for x,y in pairs[m]);print('initial',len(V),'pairs',sum(map(len,pairs.values())),flush=True)
start=time.perf_counter()
for step in range(100):
 changed=removed=0
 # Work from large rows to small rows: removing large claims also drops their dependency requirements.
 for m in sorted(list(V),reverse=True):
  k=V[m];req=max([roots.get(m,-1),base(m)]+[max(0,V[p]-1-get(z)) if m!=z else (V[p])//2 for p,z in uses[m] if p in V])
  if req<=base(m):del V[m];changed+=1;removed+=1
  elif req<k:V[m]=req;changed+=1
 # All active splits still valid, including original cutoff pairs; self-pairs handled by half threshold.
 assert all(get(x)+get(y)+1>=k for m,k in V.items() for x,y in pairs[m]),'bad certificate'
 print('pass',step,'rows',len(V),'removed',removed,'changed',changed,'sec',time.perf_counter()-start,flush=True)
 if changed==0:break
out=[]
for m,k in V.items():
 r=R[m];c=next(c for c in range(2,k//2+1) if E[c]+E[k-c]<m);assert c<=r['c'];P=pairs[m];A=P[:min(m-1,E[c-1])];M=P[addct[m]:];direct=[]
 def enc(P):
  code=0
  for i,(x,y) in enumerate(P):
   a=min(k-1,get(x));a=max(0,k-1-get(y));assert 0<=a<k and a<=get(x) and k-a-1<=get(y)
   direct.extend([(x,a),(y,k-a-1)]);code+=a*1000**i
  return code
 ac=enc(A);mc=enc(M);out.append(dict(m=m,k=k,fs=r['fs'],c=c,addCode=ac,code=mc,direct=direct))
out.sort(key=lambda r:r['m']);print('final',len(out),'primes',len({p for r in out for p,e in r['fs']}),flush=True);json.dump(out,open(f'intcomplexity/rows-min-{mode}-{LO}-{HI}.json','w'))
