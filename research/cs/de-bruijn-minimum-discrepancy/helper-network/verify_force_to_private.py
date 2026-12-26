"""Independent arithmetic/word replay of the discovered one-edit
exception-to-private routes, including exact all-parameter orbit equality.
"""
from affine_containment import cv
from affine_orbit_conflict import signature,gap,merged,may_collide
from symbolic_core_catalogue import might_core
from collections import defaultdict
from symbolic_attach_sorted import expand_base,source_forall
from symbolic_pump_multi import audit
import json,time

def same(S,T):
 a,A=signature(S);b,B=signature(T)
 return a==b and bool(set(A)&set(B))

def verify():
 t=time.monotonic();L=json.load(open('collision-source-exception-residue-private-attached.json'));I=defaultdict(list)
 for pair in json.load(open('base-nonstar-uniform.json')).values():
  for i,e in pair:
   for T,z in e[-1]:
    if tuple(z)!=(1,)*5:
     U=cv(T);I[signature(U)[0]].append(U)
 for q in L:
  S,T,V,H=map(cv,q);assert gap(S)==gap(T)==0 and gap(V)==gap(H);assert same(S,T) and same(V,H)
  w,P=expand_base(T);v,Q=expand_base(V);J=[i for i,(a,b)in enumerate(zip(w,v))if a!=b];assert len(w)==len(v)and len(J)==1
  i=J[0];assert not any(Q[i]);assert merged(tuple((a,1,p)for a,p in zip(w,Q)))==merged(T)
  assert not might_core(V) and not any(may_collide(V,U)for U in I[signature(V)[0]])
  h,C=expand_base(H);assert H[0][1]==1 and not any(H[0][2]);assert source_forall(h,C)and audit(H)[0]
 print(len(L),'parametric single-edit contacts verified exactly in',round(time.monotonic()-t,3),'seconds',flush=True)
if __name__=='__main__':verify()
