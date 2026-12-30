"""Optimize a clique cover of the exact candidate union via all maximal
conflict cliques, then assign each word to one covering clique. The MILP
need NOT prove optimality: only a verified disjoint partition is used.
"""
import itertools as I,json,sys,time
from pathlib import Path
import numpy as np
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import csc_matrix
W=list(I.product(range(3),repeat=7));V=json.load(open(sys.argv[1]));N=len(V);A=[0]*N
for i,j in I.combinations(range(N),2):
 if sum(a!=b for a,b in zip(W[V[i]],W[V[j]]))<3:A[i]|=1<<j;A[j]|=1<<i
def bits(q):
 while q:
  p=q&-q;q-=p;yield p.bit_length()-1
G=[]
def BK(R,P,X):
 if not(P|X):G.append(tuple(bits(R)));return
 pivot=max(bits(P|X),key=lambda v:(A[v]&P).bit_count())
 for v in bits(P&~A[pivot]):
  BK(R|(1<<v),P&A[v],X&A[v]);P^=1<<v;X|=1<<v
BK(0,(1<<N)-1,0)
r=[];c=[]
for j,g in enumerate(G):
 r.extend(g);c.extend([j]*len(g))
M=csc_matrix((np.ones(len(r)),(r,c)),shape=(N,len(G)))
print('maximal cliques',len(G),'size counts',np.bincount([len(g) for g in G]),flush=True)
res=milp(np.ones(len(G)),integrality=np.ones(len(G)),bounds=Bounds(0,1),constraints=LinearConstraint(M,1,np.inf),options={'time_limit':45.0,'mip_rel_gap':0.0})
print('status',res.status,'objective',res.fun,'dual',getattr(res,'mip_dual_bound',None),flush=True)
if res.x is None:sys.exit(0)
selected=[G[i] for i,x in enumerate(res.x) if x>0.5];P=set(range(N));Q=[]
for g in sorted(selected,key=len,reverse=True):
 q=sorted(P&set(g));P-=set(q)
 if q:Q.append(q)
assert not P and sorted(v for g in Q for v in g)==list(range(N))
assert all(A[i]>>j&1 for g in Q for i,j in I.combinations(g,2))
Path(sys.argv[2]).write_text(json.dumps(Q));print('partition',len(Q),'sizes',sorted(map(len,Q),reverse=True),flush=True)
