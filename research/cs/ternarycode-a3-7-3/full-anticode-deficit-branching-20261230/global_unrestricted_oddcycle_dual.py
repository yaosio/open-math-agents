"""Conditional full clique + odd-cycle rank relaxation.
All rows have explicit point lists and integer capacity: clique cap1;
cyclic conflict edges on 2k+1 distinct vertices cap k.
LP search is heuristic; integer rounded dual certificates are exact."""
import sys,itertools as I,json,random
from pathlib import Path
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix,vstack
from scipy.sparse.csgraph import dijkstra
from global_unrestricted_tetra_anticode_dual import N,rows,K,blocked,bits,M,ALL,TET
def oddcycles(x,V):
 n=len(V);pairs=[]
 for i,w in enumerate(V):
  for j in range(i):
   if K[int(w)]>>int(V[j])&1:pairs.append((i,j))
 if not pairs:return []
 a,b=np.array(pairs).T;weight=np.maximum(0,1-x[a]-x[b])
 r=np.concatenate([a,b,b+n,a+n]);c=np.concatenate([b+n,a+n,a,b])
 G=coo_matrix((np.tile(weight,4),(r,c)),shape=(2*n,2*n)).tocsr()
 D,P=dijkstra(G,directed=True,indices=np.arange(n),return_predecessors=True,limit=1-1e-7)
 out={}
 for i in np.where(D[np.arange(n),np.arange(n)+n]<1-1e-7)[0]:
  path=[int(i+n)]
  while path[-1]!=i:
   q=int(P[i,path[-1]])
   if q<0:break
   path.append(q)
  if path[-1]!=i:continue
  stack=[];seen={}
  for w in [v%n for v in path[::-1]]:
   if w in seen:
    p=seen[w];cycle=stack[p:]
    if len(cycle)>=3 and len(cycle)%2 and x[cycle].sum()>len(cycle)//2+1e-7:
     C=tuple(int(V[z]) for z in cycle);out[tuple(sorted(C))]=C
    for z in stack[p+1:]:del seen[z]
    stack=stack[:p+1]
   else:seen[w]=len(stack);stack.append(w)
 return sorted(out.values(),key=lambda R:len(R))
def du(S,limit=4.0):
 B=blocked(S);V=np.array(list(bits(ALL&~B)));A=M[:,V];active=np.flatnonzero(np.diff(A.indptr))
 al=np.zeros(N,bool);al[V]=True;T=TET[al[TET].all(axis=1)]
 pos=np.full(N,-1,int);pos[V]=np.arange(len(V))
 X=coo_matrix((np.ones(4*len(T),dtype=np.int64),(np.repeat(np.arange(len(T)),4),pos[T].ravel())),shape=(len(T),len(V))).tocsr()
 A=vstack([A[active],X],format='csr');extra=[];seen=set();b=np.ones(A.shape[0])
 for it in range(8):
  z=linprog(-np.ones(len(V)),A_ub=A,b_ub=b,bounds=(0,None),method='highs',options={'time_limit':limit})
  if not z.success:return None
  scale=10**6;v=np.maximum(0,np.ceil(-z.ineqlin.marginals*scale)).astype(np.int64);u=int(np.dot(v,b.astype(np.int64)))
  if u<100*scale:break
  if it==7:return None
  L=[R for R in oddcycles(z.x,V) if tuple(sorted(R)) not in seen]
  if not L:return None
  for R in L:seen.add(tuple(sorted(R)))
  ri=np.repeat(np.arange(len(L)),[len(R) for R in L]);ci=pos[np.concatenate(L)]
  A=vstack([A,coo_matrix((np.ones(len(ri)),(ri,ci)),shape=(len(L),len(V)))],format='csr')
  extra.extend(L);b=np.concatenate([b,[len(R)//2 for R in L]])
 out=[];cover=np.zeros(N,np.int64)
 for i in np.flatnonzero(v):
  if i<len(active):R=list(rows[active[i]]);kind='clique'
  elif i<len(active)+len(T):R=list(map(int,T[i-len(active)]));kind='clique'
  else:R=list(extra[i-len(active)-len(T)]);kind='cycle'
  q=int(v[i]);cover[R]+=q;out.append((kind,R,int(b[i]),q))
 assert np.all(cover[V]>=scale)
 low=sum(1<<int(i) for i in np.flatnonzero(cover<scale));assert not (low&~B)
 Q=list(S)
 for i in list(Q):
  a=[v for v in Q if v!=i]
  if not (low&~blocked(a)):Q=a
 return dict(words=Q,scale=scale,upper=u,dual=out,deficient=list(bits(low)),allowed=len(V),cycle_rows=len(extra),rounds=it+1)
def main():
 rng=random.Random(723);out=[]
 for j,p in enumerate(sys.argv[2:]):
  A=list(map(int,Path(p).read_text().split()));S=[]
  for w in A:
   if all(not(K[w]>>v&1) for v in S):S.append(w)
  assert len(S)>=20
  r=du(S);print('seed',j,len(S),'result',bool(r),flush=True)
  if r is None:continue
  S=r['words'];failed=set();tests=1
  while True:
   c=[0]*N
   for kind,R,cap,v in r['dual']:
    for a in R:c[a]+=v
   B=blocked(S);order=[]
   for w in S:
    if w in failed:continue
    Q=[v for v in S if v!=w];new=B&~blocked(Q)
    loss=sum(max(0,r['scale']-c[v]) for v in bits(new));order.append((loss,new.bit_count(),rng.random(),w,Q))
   if not order:break
   _,_,_,w,Q=min(order);tests+=1;t=du(Q)
   if t is None:failed.add(w);continue
   r=t;S=r['words'];print(j,'size',len(S),'bound',r['upper']/r['scale'],'cycles',r['cycle_rows'],'rounds',r['rounds'],'tests',tests,flush=True)
  out.append(r);Path(sys.argv[1]).write_text(json.dumps(out));print('FINAL',j,len(S),'bound',r['upper']/r['scale'],'cycles',r['cycle_rows'],'tests',tests,flush=True)
if __name__=='__main__':main()
