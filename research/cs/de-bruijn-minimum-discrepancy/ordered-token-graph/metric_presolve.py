"""Exact combinatorial presolve for the labelled balance graph.
Propagate singleton word labels and vertex in/out conservation bounds;
remove all arcs outside the root's possible strongly connected component.
Every removal is necessary for a connected correct Euler witness. No
floating arithmetic is used in this presolve. Root SCC and bounds are
recomputed until a fixed point, then feed the smaller graph to MILP.
"""
import metric_box as M,ordered_tokens as O
from metric_extend import extract,extend,states
from collections import defaultdict,Counter
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
import numpy as np,time,sys

def prune(V,E,L):
 m=len(E);nv=len(V);Lidx={};Inc=[[]for _ in range(nv)];Out=[[]for _ in range(nv)]
 for j,I in enumerate(L):
  for i in I:Lidx[i]=j
 for i,(u,v,w)in enumerate(E):
  if u!=v:Out[u].append(i);Inc[v].append(i)
 A=np.ones(m,dtype=bool);F=np.zeros(m,dtype=bool);root=E[L[0][0]][0];rounds=0;t=time.monotonic()
 def force(i):
  if not A[i]:raise ValueError('forced absent arc')
  F[i]=True
 def remove(i):
  if F[i]:raise ValueError('removed forced arc')
  A[i]=False
 while True:
  old=(int(A.sum()),int(F.sum()));rounds+=1
  for I in L:
   J=[i for i in I if A[i]];K=[i for i in J if F[i]]
   if not J or len(K)>1:raise ValueError('label contradiction')
   if K:
    for i in J:
     if i!=K[0]:remove(i)
   elif len(J)==1:force(J[0])
  for u in range(nv):
   p=[i for i in Inc[u]if A[i]];q=[i for i in Out[u]if A[i]];p0=sum(F[i]for i in p);q0=sum(F[i]for i in q)
   if p0>len(q)or q0>len(p):raise ValueError('flow contradiction')
   if p0==len(q):
    for i in q:force(i)
    for i in p:
     if not F[i]:remove(i)
   if q0==len(p):
    for i in p:force(i)
    for i in q:
     if not F[i]:remove(i)
  rr=[];cc=[]
  for i,(u,v,w)in enumerate(E):
   if A[i]:rr.append(u);cc.append(v)
  G=coo_matrix((np.ones(len(rr),dtype=np.int8),(rr,cc)),shape=(nv,nv)).tocsr();_,C=connected_components(G,directed=True,connection='strong');c=C[root]
  for i,(u,v,w)in enumerate(E):
   if A[i]and(C[u]!=c or C[v]!=c):remove(i)
  new=(int(A.sum()),int(F.sum()))
  print('presolve round',rounds,'active',new[0],'forced',new[1],'seconds',round(time.monotonic()-t,3),flush=True)
  if new==old:break
 # Drop all nonchosen alternatives of fixed labels; compact vertices.
 D={};W={};G=[];K=[[]for _ in L]
 def vid(i):
  if i not in D:D[i]=len(D)
  return D[i]
 rev=[None]*nv
 for x,i in V.items():rev[i]=x
 for i,(u,v,w)in enumerate(E):
  if not A[i]:continue
  j=len(G);K[Lidx[i]].append(j);G.append((vid(u),vid(v),w))
 for i,j in D.items():W[rev[i]]=j
 print('presolved',len(E),'->',len(G),'arcs',nv,'->',len(W),'vertices',flush=True)
 return W,G,K

def solve_ext(f,n,i,timeout):
 d=extract(f,n);S=sorted((states(D,n),a,D)for a,D in extend(d,n));s,a,D=S[i];k=len(D);print('extension',i,'states',s,'a',a,flush=True);M.D=D
 def ar(k,n):
  try:return prune(*M.box_arcs(k,n))
  except ValueError as e:print('exact propagation contradiction:',e,flush=True);raise SystemExit(0)
 O.arcs=ar;O.solve(k,n,timeout,True)
if __name__=='__main__':solve_ext(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]))
