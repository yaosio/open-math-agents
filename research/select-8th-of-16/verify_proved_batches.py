"""Independent multi-batch replay. Same-size references only use the
already independently verified fourteen-key graph. Smaller oracle inputs
are explicitly conditional and must be discharged in another stratum."""
import sys,os,json,gzip,time,hashlib,collections
from pathlib import Path
from functools import lru_cache
import verify_no as V
import replay_verified_chain as R
from fast_projection import known
from projection_bound import matching_cost,TABLE,below
from disk_oracle import normalize,degree_key
from forward_lower import same
def key(P,k):
 h=degree_key(P,k)
 return min(h,degree_key(below(P),k))if k==len(P)+1-k else h
db=collections.defaultdict(list)
with gzip.open('median14-globaldom-graph.json.gz','rt')as f:G=json.load(f)
for _,P,k,v in G['base']:
 P,k=normalize(tuple(P),k);db[key(P,k)].append((P,k,v))
for _,i,r in G['nodes']:
 P,k=normalize(tuple(r['P']),r['k']);db[key(P,k)].append((P,k,r['b']+1))
del G
level=0
@lru_cache(maxsize=200000)
def base(P,k):
 P,k=normalize(P,k);v=-1
 for Q,j,w in db.get(key(P,k),()):
  if w>v and same(P,k,Q,j):v=w
 if len(P)<level:
  w=known(P,k,True)
  if w is not None:v=max(v,w)
  c=matching_cost(P)
  if c is not None:v=max(v,TABLE[len(P)][k-1]-c)
 return v
V.lb=base
t=time.monotonic();total=roots=0
for path in sys.argv[1:]:
 f=Path(path);inp=Path(path.removesuffix('.json'))
 targets={}
 for l in inp.read_text().splitlines():
  i,n,k,v,*P=map(int,l.split());targets[i]=(tuple(P),k,v)
 n0=len(next(iter(targets.values()))[0])
 if level!=n0:
  level=n0;base.cache_clear();V.bound.cache_clear();V.checked_cut.cache_clear()
 data=f.read_bytes();d=json.loads(data);ids=list(map(int,Path(path+'.ids').read_text().splitlines()))
 assert len(ids)==len(d['roots'])
 for i,j in zip(ids,d['roots']):
  P,k,v=targets[i];r=d['nodes'][j];assert r['b']==v-1 and same(P,k,tuple(r['P']),r['k'])
 checked=R.check(d);total+=checked;roots+=len(ids)
 print('VERIFIED',f.name,checked,'nodes',len(ids),'roots',hashlib.sha256(data).hexdigest(),'total',total,roots,'sec',round(time.monotonic()-t,1),flush=True)
