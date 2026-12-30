"""Minimize a global forbidden pattern by exact set cover of a certified
dual's deficient vertices, restricted to a known valid 99-word parent.
A feasible cover is an independently checkable forbidden mask; MILP
optimality not needed. This permits global rearrangement, not just
one/two word deletion or replacement.
"""
import sys,json
from pathlib import Path
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import csc_matrix
from global_unrestricted_anticode_conditional_dual import W,K,blocked
F=json.load(open(sys.argv[1]));out=[]
for j,(r,path) in enumerate(zip(F,sys.argv[3:])):
 A=list(map(int,Path(path).read_text().split()));S=[]
 for w in A:
  if all(not(K[w]>>v&1) for v in S):S.append(w)
 assert set(r['words'])<=set(S);D=r['deficient'];R=[];C=[]
 for i,w in enumerate(D):
  for k,v in enumerate(S):
   if K[v]>>w&1:R.append(i);C.append(k)
 M=csc_matrix((np.ones(len(R)),(R,C)),shape=(len(D),len(S)))
 z=milp(np.ones(len(S)),integrality=np.ones(len(S)),bounds=Bounds(0,1),constraints=LinearConstraint(M,1,np.inf),options={'time_limit':12.0})
 if z.x is None:print(j,'no incumbent',flush=True);continue
 T=[S[k] for k,v in enumerate(z.x) if v>0.5];assert all(blocked(T)>>w&1 for w in D)
 if len(T)>len(r['words']):T=r['words']
 # Single deletion minimality for exact replay.
 for w in list(T):
  B=[v for v in T if v!=w]
  Z=blocked(B)
  if all(Z>>v&1 for v in D):T=B
 s=dict(r);s['words']=T;out.append(s);print(j,'old',len(r['words']),'new',len(T),'milp status',z.status,'lower',getattr(z,'mip_dual_bound',None),flush=True)
 Path(sys.argv[2]).write_text(json.dumps(out))
