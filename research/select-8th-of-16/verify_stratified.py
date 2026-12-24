"""Independent check of stratified search: numerical lower bounds are
allowed only at strictly smaller key counts. Also checks every root
against the requested target. No checkpoint lower indices loaded."""
import json,sys
from functools import lru_cache
import verify_no as V
import replay_verified_chain as R
from fast_projection import known
from projection_bound import matching_cost,TABLE
from disk_oracle import normalize
from forward_lower import same
level=int(sys.argv[1]);path=sys.argv[2];targets={}
for l in open(sys.argv[3]):
 i,n,k,v,*p=map(int,l.split());targets[i]=(p,k,v)
@lru_cache(maxsize=100000)
def base(P,k):
 P,k=normalize(P,k);n=len(P)
 if n>=level:return -1
 v=known(P,k,True);v=-1 if v is None else v
 c=matching_cost(P)
 if c is not None:v=max(v,TABLE[n][k-1]-c)
 return v
V.lb=base
d=json.load(open(path));ids=[int(x)for x in open(path+'.ids')];assert len(ids)==len(d['roots'])
for i,j in zip(ids,d['roots']):
 p,k,v=targets[i];r=d['nodes'][j];assert r['b']==v-1 and same(tuple(p),k,tuple(r["P"]),r["k"])
n=R.check(d);print('VERIFIED stratified',level,'keys,',len(ids),'requested roots,',n,'proof nodes, no same-or-larger numerical lower inputs')
