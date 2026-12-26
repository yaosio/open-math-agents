"""Independent exact checker for a cyclic de Bruijn word and discrepancy.
Linear prefix extrema, no reliance on solver state or orbit construction."""
import json,sys
from itertools import product
from pathlib import Path
def check(n,k,p):
 if str(p).endswith('.2bit.gz'):
  import gzip
  assert k==4
  w=[(b>>shift)&3 for b in gzip.decompress(Path(p).read_bytes()) for shift in (6,4,2,0)]
 else:
  a=json.load(open(p))
  w=a['word'] if isinstance(a,dict) else a
 N=k**n
 assert len(w)==N and all(0<=x<k for x in w)
 ww=w+w[:n-1];seen=set()
 for i in range(N):
  v=0
  for a in ww[i:i+n]:v=v*k+a
  assert v not in seen,(i,v)
  seen.add(v)
 assert len(seen)==N
 c=[0]*k;low=[[0]*k for _ in range(k)];high=[[0]*k for _ in range(k)]
 for x in w:
  c[x]+=1
  for a in range(k):
   for b in range(k):
    d=c[a]-c[b];low[a][b]=min(low[a][b],d);high[a][b]=max(high[a][b],d)
 assert len(set(c))==1 and c[0]==N//k
 D=max(high[a][b]-low[a][b]for a in range(k)for b in range(k))
 assert D==n
 print(p,'distinct words',N,'discrepancy',D,flush=True)
if __name__=='__main__':
 check(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
