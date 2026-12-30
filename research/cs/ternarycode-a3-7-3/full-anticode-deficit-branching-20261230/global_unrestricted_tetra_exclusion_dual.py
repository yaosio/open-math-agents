"""Add parity tetrahedron diameter-two clique rows to the unconditional
radius-one-ball/plane anticode dual. Column generation uses exact LP
candidate weights, but every rounded certificate is checked in integers.
Rows are serialized as explicit vertex sets; no trust in row IDs."""
import sys,itertools as I,json,time,random
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from global_unrestricted_anticode_conditional_dual import W,N,rows,K,blocked,bits,M,ALL
P=np.array([729,243,81,27,9,3,1])
tet=[]
for T in I.combinations(range(7),3):
 C=[j for j in range(7) if j not in T]
 for symbols in I.product(list(I.combinations(range(3),2)),repeat=3):
  base=np.array([sum(symbols[i][v]*P[t] for i,(t,v) in enumerate(zip(T,q))) for q in I.product(range(2),repeat=3)])
  odd=np.array([1,2,4,7]);even=np.array([0,3,5,6])
  for z in I.product(range(3),repeat=4):
   a=sum(x*P[j] for x,j in zip(z,C));tet.append(a+base[even]);tet.append(a+base[odd])
TET=np.array(tet,dtype=np.int16)
assert len(TET)==153090
def du(S,limit=4.0,E=()):
 B=blocked(S)|sum(1<<v for v in E);V=np.array(list(bits(ALL&~B)));A=M[:,V];active=np.flatnonzero(np.diff(A.indptr))
 al=np.zeros(N,bool);al[V]=True
 # Any partial tetra of <=3 points is contained in an existing ball.
 # Only full allowed tetra need new rows; include ALL in one LP.
 T=TET[al[TET].all(axis=1)]
 pos=np.full(N,-1,int);pos[V]=np.arange(len(V))
 from scipy.sparse import vstack
 X=coo_matrix((np.ones(4*len(T),dtype=np.int64),(np.repeat(np.arange(len(T)),4),pos[T].ravel())),shape=(len(T),len(V))).tocsr()
 A=vstack([A[active],X],format='csr')
 z=linprog(-np.ones(len(V)),A_ub=A,b_ub=np.ones(A.shape[0]),bounds=(0,None),method='highs',options={'time_limit':limit})
 if not z.success:return None,len(T),None
 scale=10**6;v=np.maximum(0,np.ceil(-z.ineqlin.marginals*scale)).astype(np.int64);u=int(v.sum())
 if u>=100*scale:return None,len(T),-z.fun
 out=[];cover=np.zeros(N,np.int64)
 for i in np.flatnonzero(v):
  R=list(rows[active[i]]) if i<len(active) else list(map(int,T[i-len(active)]));q=int(v[i]);cover[R]+=q;out.append((R,q))
 assert np.all(cover[V]>=scale)
 low=sum(1<<int(i) for i in np.flatnonzero(cover<scale));assert not (low&~B)
 Q=list(S)
 for i in list(Q):
  a=[v for v in Q if v!=i]
  if not (low&~(blocked(a)|sum(1<<v for v in E))):Q=a
 return dict(words=Q,scale=scale,upper=u,dual=out,deficient=list(bits(low)),allowed=len(V),tetra_rows=len(T),excluded=list(E)),len(T),-z.fun
def main():
 rng=random.Random(723);out=[]
 for j,p in enumerate(sys.argv[2:]):
  A=list(map(int,Path(p).read_text().split()));S=[]
  for w in A:
   if all(not(K[w]>>v&1) for v in S):S.append(w)
  assert len(S)>=26
  r,n,b=du(S);print('seed',j,len(S),'tetra',n,'LP',b,flush=True)
  if r is None:continue
  S=r['words'];failed=set();tests=1
  while True:
   c=[0]*N
   for R,v in r['dual']:
    for a in R:c[a]+=v
   B=blocked(S);order=[]
   for w in S:
    if w in failed:continue
    Q=[v for v in S if v!=w];new=B&~blocked(Q)
    loss=sum(max(0,r['scale']-c[v]) for v in bits(new));order.append((loss,new.bit_count(),rng.random(),w,Q))
   if not order:break
   _,_,_,w,Q=min(order);tests+=1;t,n,b=du(Q)
   if t is None:failed.add(w);continue
   r=t;S=r['words'];print(j,'size',len(S),'bound',r['upper']/r['scale'],'tetra',n,'tests',tests,flush=True)
  out.append(r);Path(sys.argv[1]).write_text(json.dumps(out));print('FINAL',j,len(S),'bound',r['upper']/r['scale'],'tests',tests,flush=True)
if __name__=='__main__':main()
