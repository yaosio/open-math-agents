"""Independent check, forbids all 15-key (and larger) numerical lower
bounds and forward contracts. Only published <=14 symmetric/matching
bounds, small corpus, and analytic formulae remain.
"""
import json,sys
import verify_no as V
import replay_verified_chain as R
from fast_projection import known
from projection_bound import matching_cost,TABLE
from disk_oracle import normalize
from functools import lru_cache
@lru_cache(maxsize=100000)
def base(P,k):
 P,k=normalize(P,k);n=len(P)
 if n>=15:return -1
 v=known(P,k,True)
 v=-1 if v is None else v
 c=matching_cost(P)
 if c is not None:v=max(v,TABLE[n][k-1]-c)
 return v
V.lb=base
d=json.load(open('no15-root-proof.json'));r=d['nodes'][d['root']];assert r['P']==[0]*15 and r['k']==8 and r['b']==26
n=R.check(d);print('VERIFIED n15 median no26 using only smaller lower bounds; proof nodes',n)
