"""Exact restricted large-neighborhood repair; no full-space brute force.
A selected deletion cavity fixes every incumbent outside it. The residual
candidate word has no fixed conflict; each word uses 15 ball resources.
"""
import numpy as np,itertools,time,sys,glob,random
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import csc_matrix
N=3**7; W=np.array(list(itertools.product(range(3),repeat=7)),dtype=np.int8); P=3**np.arange(6,-1,-1)
D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2); B=(D<=1); C=(D<=2)
R=np.random.default_rng(123456)
def codefile(f):return np.array([int(np.array(list(map(int,x.strip())))@P) for x in open(f)])
def save(c,f):
 assert len(set(c))==len(c) and np.min(D[np.ix_(c,c)]+7*np.eye(len(c)))>=3
 with open(f,'w') as f:f.writelines(''.join(map(str,W[x]))+'\n' for x in c)
def cavity(seed,delete,timeout=1.5,neutral=False):
 fixed=seed[~delete]; rem=seed[delete]
 possible=np.flatnonzero(~C[:,fixed].any(axis=1)); mask=B[:,possible]
 rows,cols=np.nonzero(mask);A=csc_matrix((np.ones(len(rows)),(rows,cols)),shape=mask.shape)
 t=time.perf_counter()
 # Feasibility rather than proving numerical objective optimality.
 target=len(rem)+int(not neutral)
 if len(possible)<target:return None,len(possible),2,0
 obj=R.uniform(-0.1,0.1,len(possible)) if neutral else np.zeros(len(possible))
 r=milp(obj,integrality=np.ones(len(possible)),bounds=Bounds(0,1),constraints=[LinearConstraint(A,0,1),LinearConstraint(np.ones((1,len(possible))),target,target)],options={'time_limit':timeout})
 if r.x is not None:
  a=possible[r.x>.5]; out=np.concatenate([fixed,a]);assert len(out)==len(fixed)+target and np.min(D[np.ix_(out,out)]+7*np.eye(len(out)))>=3
  return out,len(possible),r.status,time.perf_counter()-t
 return None,len(possible),r.status,time.perf_counter()-t
def shapes(seed):
 for k in range(7):
  for v in range(3):yield f'slice{k}={v}',W[seed,k]==v
 for i,j in itertools.combinations(range(7),2):
  for a,b in itertools.product(range(3),repeat=2):
   yield f'cross{i},{j}:{a},{b}',(W[seed,i]==a)&(W[seed,j]==b)
def main():
 files=sorted(glob.glob('orbseed-*.txt'));idx=int(sys.argv[1]);seed=codefile(files[idx]);print('seed',files[idx],flush=True)
 counts={};t0=time.time();n=0;alts=0
 for name,delete in shapes(seed):
  if delete.sum()<2:continue
  out,c,status,t=cavity(seed,delete,1.5)
  n+=1;counts[status]=counts.get(status,0)+1
  if out is not None:save(out,f'ANSWER-{idx}.txt');print('FOUND',name,len(out),flush=True);return
  if n<=21 or n%25==0:print(name,'delete',delete.sum(),'candidates',c,'status',status,'seconds',round(t,4),flush=True)
 print('cavity gain search',n,'status',counts,'time',time.time()-t0,flush=True)
 # Try large exact repairs after choosing a fixed slice; maintain same
 # cardinality and use random linear objective to select a different code.
 for step in range(100):
  i=R.integers(7);a=R.integers(3);delete=W[seed,i]==a
  out,c,status,t=cavity(seed,delete,.5,True)
  if out is not None and set(out)!=set(seed):
   alts+=1;seed=out;save(seed,f'neutral-{idx}-{alts}.txt')
   if alts%5==0:print('neutral alternatives',alts,'step',step,flush=True)
   # Test each slice after changes; time-limit is not a negative proof.
   for j in range(7):
    o,c2,st,t2=cavity(seed,W[seed,j]==R.integers(3),.3)
    if o is not None:save(o,f'ANSWER-{idx}.txt');print('FOUND',len(o),flush=True);return
 print('done neutral',alts,time.time()-t0,flush=True)
if __name__=='__main__':main()
