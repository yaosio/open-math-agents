"""Independent replay of a stratified batch with same-size lower
inputs allowed only from the independently verified unconditional
median graph. The ordinary numerical oracle remains restricted to
strictly smaller sizes."""
import json,gzip,sys,collections
from functools import lru_cache
import verify_no as V
import replay_verified_chain as R
from fast_projection import known
from projection_bound import matching_cost,TABLE,below
from disk_oracle import normalize,degree_key
from forward_lower import same
level=int(sys.argv[1]);path=sys.argv[2];inp=sys.argv[3]
def key(P,k):
 h=degree_key(P,k)
 return min(h,degree_key(below(P),k))if k==len(P)+1-k else h
db=collections.defaultdict(list)
with gzip.open('median14-globaldom-graph.json.gz','rt')as f:G=json.load(f)
def add(P,k,v):
 P,k=normalize(tuple(P),k);db[key(P,k)].append((P,k,v))
for tag,P,k,v in G['base']:add(P,k,v)
for _,i,r in G['nodes']:add(r['P'],r['k'],r['b']+1)
@lru_cache(maxsize=100000)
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
targets={}
for l in open(inp):
 i,n,k,v,*P=map(int,l.split());targets[i]=(tuple(P),k,v)
d=json.load(open(path));ids=list(map(int,open(path+'.ids')))
for i,j in zip(ids,d['roots']):
 P,k,v=targets[i];r=d['nodes'][j];assert r['b']==v-1 and same(P,k,tuple(r['P']),r['k'])
n=R.check(d)
print('VERIFIED',len(ids),'reuse roots',n,'nodes; same-size lower facts only from independent median proof')
