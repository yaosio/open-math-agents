"""Verify every reuse map against an explicit checked embedding.
The proposed permutations come from native search, but relation
inclusion, dimensions, budgets, and ID coverage are checked independently.
References to stratum nodes remain conditional on smaller-input proofs."""
import sys,json,gzip,collections,time,os
from functools import lru_cache
from array import array
from pathlib import Path
from disk_oracle import normalize
from projection_bound import below,bits,static
from rank2 import exact_extreme
from chronological_dominance import inclusion
source,srcs,mapped,unresolved=sys.argv[1:5]
t=time.monotonic();width=19;rows=array('H')
for line in open(source):
 i,n,k,v,*P=map(int,line.split())
 assert i==len(rows)//width and n==len(P) and n<=16
 rows.extend([n,k,v]+P+[0]*(16-n))
N=len(rows)//width;seen=bytearray(N)
def get(i):
 assert 0<=i<N
 off=i*width;n,k,v=rows[off:off+3]
 P=tuple(rows[off+3:off+3+n]);P,k=normalize(P,k)
 return P,k,v
print('loaded',N,'requests',round(time.monotonic()-t,2),flush=True)
with gzip.open('median14-globaldom-graph.json.gz','rt')as f:G=json.load(f)
med={(sid,i):(tuple(r['P']),r['k'],r['b']+1)for sid,i,r in G['nodes']}
medbase={(tag,tuple(P),k):v for tag,P,k,v in G['base']}
del G
files=Path(srcs).read_text().splitlines()
@lru_cache(maxsize=None)
def load(sid):
 d=json.load(open(files[sid]));return [(tuple(r['P']),r['k'],r['b']+1)for r in d['nodes']]
def valid(P,Q,f):
 return f is not None and sorted(f)==list(range(len(P))) and len(P)==len(Q) and all(Q[f[i]]>>f[j]&1 for i,row in enumerate(P) for j in bits(row))
def check_map(P,k,v,Q,j,w):
 Q,j=normalize(Q,j)
 assert len(P)==len(Q) and w>=v,(P,k,v,Q,j,w)
 if k!=j:
  assert k+j==len(P)+1;P=below(P);k=j;rev=True
 else:rev=False
 f=inclusion(P,Q)
 if f is None and 2*k==len(P)+1:P=below(P);f=inclusion(P,Q);rev=not rev
 assert valid(P,Q,f),(P,k,v,Q,j,w,f)
 return rev,f
stats=collections.Counter()
with gzip.open(mapped,'rt')as f,gzip.open(mapped+'.verified.gz','wt',compresslevel=3)as out:
 for j,l in enumerate(f):
  i,r=json.loads(l);assert not seen[i];seen[i]=1;P,k,v=get(i);tag,*a=r
  if tag=='median-node':Q,h,w=med[tuple(a)];mp=check_map(P,k,v,Q,h,w)
  elif tag=='median-base':
   tt,Q,h,w=a;assert medbase[tt,tuple(Q),h]>=w;mp=check_map(P,k,v,tuple(Q),h,w)
  elif tag in ('stratum-node','source'):sid,node=a;Q,h,w=load(sid)[node];mp=check_map(P,k,v,Q,h,w)
  elif tag=='derived':
   n,h,w=a;assert P==(0,)*n and k==h and w>=v and ((n==15 and ((h==8 and w<=27)or(h==7 and w<=26)))or(n==16 and h==8 and w<=28));mp=None
  elif tag=='static':assert static(P,k)>=v;mp=None
  else:
   assert tag=='extreme';e=exact_extreme(P,k);assert e is not None and e>=v;mp=None
  stats[tag]+=1;out.write(json.dumps([i,r,mp],separators=(',',':'))+'\n')
  if (j+1)%100000==0:print('verified',j+1,stats,'sec',round(time.monotonic()-t,1),flush=True)
for l in open(unresolved):
 i,n,k,v,*P=map(int,l.split());assert not seen[i];seen[i]=1;assert get(i)==(tuple(P),k,v);stats['unresolved']+=1
assert all(seen)
print('VERIFIED',N,stats,'seconds',round(time.monotonic()-t,1),flush=True)
