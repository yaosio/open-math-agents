"""Target-conditioned five-word anchor LP shaving within a literal
union. For compatible A (size5), remaining95 must lie in pool outside
its closed conflicts. Exact full clique dual cost<95 excludes A.
Heuristic ordering by smallest residual; all certificate arithmetic
checked independently. No claim on untested anchors."""
import sys,json,gzip,itertools as I,collections
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,vstack
from global_unrestricted_tetra_anticode_dual import rows,N,M,TET,W,K,bits
R=json.load(open(sys.argv[1]));idx=int(sys.argv[2]);S=R[idx]['words'];V=np.array(S);Vb=sum(1<<w for w in S);A=set()
for T in I.combinations(range(7),3):
 G=collections.defaultdict(list)
 for w in S:G[tuple(W[w][j] for j in T)].append(w)
 for B in G.values():
  B=sorted(B)
  def dfs(P,z,j):
   if len(P)==5:A.add(tuple(P));return
   if len(B)-j<5-len(P):return
   for k in range(j,len(B)):
    w=B[k]
    if z>>w&1:continue
    dfs(P+[w],z|K[w],k+1)
  dfs([],0,0)
D={}
for P in sorted(A):
 U=Vb
 for w in P:U&=~(K[w]|1<<w)
 D.setdefault(U,P)
T=TET[np.isin(TET,V).all(axis=1)];pos=np.full(N,-1,int);pos[V]=np.arange(len(V))
B=M[:,V];active=np.flatnonzero(np.diff(B.indptr));X=coo_matrix((np.ones(4*len(T),dtype=np.int64),(np.repeat(np.arange(len(T)),4),pos[T].ravel())),shape=(len(T),len(V))).tocsr()
B=vstack([B[active],X],format='csr');b=np.ones(B.shape[0]);scale=10**6;out=[];hist=[];lim=int(sys.argv[4])
offset=int(sys.argv[5]);fout=gzip.open(sys.argv[3],"wt");
for j,U in enumerate(sorted(D,key=lambda u:(u.bit_count(),u))[offset:offset+lim]):
 Q=np.array(list(bits(U)));C=B[:,pos[Q]];a=np.flatnonzero(np.diff(C.indptr));z=linprog(-np.ones(len(Q)),A_ub=C[a],b_ub=b[a],bounds=(0,None),method='highs',options={'time_limit':2})
 if z.success:
  y=np.maximum(0,np.ceil(-z.ineqlin.marginals*scale)).astype(np.int64);c=int(y.sum());hist.append(c/scale)
  if c<95*scale:
   L=[];cover=np.zeros(N,np.int64)
   for i in np.flatnonzero(y):
    h=a[i];P=list(rows[active[h]]) if h<len(active) else list(map(int,T[h-len(active)]));L.append((P,int(y[i])));cover[P]+=y[i]
   assert np.all(cover[Q]>=scale)
   out.append(dict(pool=idx,anchor=D[U],scale=scale,upper=c,dual=L))
   fout.write(json.dumps(out[-1],separators=(',',':'))+'\n');fout.flush()
 if j%50==49:print('checked',j+1,'excluded',len(out),'min bound',min(hist,default=0),'latest',hist[-1] if hist else 0,flush=True)
fout.close();print('END',min(lim,len(D)-offset),'of',len(D),'excluded',len(out),'bounds min/max',min(hist,default=0),max(hist,default=0),flush=True)
