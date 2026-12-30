"""Global two-color folding inequality. Puncture coordinate i and merge two
color classes only on a fixed compatible bipartite independent set.
The selected tails remain a pure length-six distance-three code, cap38.
Separate arbitrary folding sets by weighted bipartite min-cut, with
conditional fourth-order moment weights. Cut validity does not depend on
conditional Lyons caps or saturated endpoint.
"""
import numpy as np,sys,time
from itertools import product,combinations
from collections import defaultdict,deque
from pathlib import Path
from scipy.sparse import csr_matrix,save_npz
from scipy.sparse.csgraph import maximum_flow,breadth_first_order
M=int(sys.argv[1]);mode=sys.argv[2];cache=Path('scratch-cache');prefix=cache/f'four-point-{M}-{mode}'
v=np.load(str(prefix)+'-strong-candidate.npy');nv=len(v);N=2187;vv=np.r_[v,0.]
F=np.array(list(product(range(3),repeat=7)),np.int8);T=729
G=np.array(list(product(range(3),repeat=6)),np.int8);D=np.zeros((T,T),np.int8)
for i in range(6):D+=G[:,i,None]!=G[None,:,i]
L,R=np.where(D<=2);ri=np.r_[L,np.full(T,2*T),np.arange(T)+T];ci=np.r_[R+T,np.arange(T),np.full(T,2*T+1)]
inf=np.full(len(L),100000000,np.int64)
groups=[[np.flatnonzero(F[:,i]==a) for a in range(3)] for i in range(7)]
for i in range(7):
 assert all(np.array_equal(np.delete(F[groups[i][a]],i,axis=1),G) for a in range(3))
raw=np.fromfile('/tmp/a373-four-point-maps.bin',dtype=np.int32);vn,nr=raw[:2];p=2;assert vn==nv
rows=[];seen=set();checks=0;violations=0;t0=time.monotonic()
def vec(ids,w):
 return np.bincount(np.where(ids<0,nv,ids),weights=w,minlength=nv+1)[:nv].astype(np.int64)
for anum in range(nr):
 idx,k=map(int,raw[p:p+2]);p+=2;W=raw[p:p+7*k].reshape(k,7).astype(np.int8);p+=7*k;V=raw[p:p+(1<<k)*(N+1)].reshape(1<<k,N+1);p+=(1<<k)*(N+1)
 axes={}
 for j in range(7):axes.setdefault(tuple(W[:,j]),j)
 # all selected or one unselected anchor; exact validity also for any other event.
 events=[(1<<k)-1]
 if k>=1:events.extend(((1<<k)-1)^(1<<j) for j in range(k))
 for selected in events:
  comp=((1<<k)-1)^selected;I=[];sg=[];j=comp
  while True:
   I.append(selected|j);sg.append((-1)**j.bit_count())
   if not j:break
   j=(j-1)&comp
  I=np.array(I);sg=np.asarray(sg,np.int64);base=vec(V[I,0],sg);bval=float(base@v)
  if bval<1e-8:continue
  MI=V[I,1:];Yv=(vv[np.where(MI<0,nv,MI)]*sg[:,None]).sum(axis=0)
  for col,i in axes.items():
   missing=[a for a in range(3) if a not in set(col)]
   for a,b in combinations(range(3),2):
    if [z for z in missing if z in (a,b)]!=missing[:sum(z in (a,b) for z in missing)]:continue
    A=groups[i][a];B=groups[i][b];u=np.rint(np.maximum(Yv[A]/bval,0)*100000).astype(np.int64);w=np.rint(np.maximum(Yv[B]/bval,0)*100000).astype(np.int64)
    # For any actual code realization selected words within each part already
    # form a distance-three tail code; edges across parts rule out merging.
    data=np.r_[inf,u,w];C=csr_matrix((data,(ri,ci)),shape=(2*T+2,2*T+2));C.eliminate_zeros()
    result=maximum_flow(C,2*T,2*T+1);res=C-result.flow;res.eliminate_zeros();assert np.all(res.data>=0)
    reachable=np.zeros(2*T+2,bool);reachable[breadth_first_order(res,2*T,directed=True,return_predecessors=False)]=True
    X=np.r_[A[reachable[:T]],B[~reachable[T:2*T]]];checks+=1
    # Certify compatibility independently of rounding and flow value.
    assert not np.any(D[np.ix_(np.flatnonzero(reachable[:T]),np.flatnonzero(~reachable[T:2*T]))]<=2)
    vi=float(Yv[X].sum()-38*bval)
    if vi<=1e-7:continue
    r=vec(MI[:,X].ravel(),np.repeat(sg,len(X)))-38*base;assert abs(r@v-vi)<1e-7*max(1,vi)
    g=max(1,int(np.gcd.reduce(np.abs(r))));r//=g;violations+=1
    if r.tobytes() not in seen:seen.add(r.tobytes());rows.append(r)
 print('anchor',anum,'flows',checks,'violations',violations,'unique',len(rows),'sec',round(time.monotonic()-t0,2),flush=True)
R=csr_matrix(np.array(rows,np.int64).reshape(-1,nv));save_npz(str(prefix)+'-fold-cuts.npz',R);print('RESULT',R.shape,flush=True)
