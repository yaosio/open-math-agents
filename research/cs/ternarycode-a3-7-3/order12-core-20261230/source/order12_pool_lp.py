"""Exact dual certificate for a fractional packing bound on residual pools.
Average by the known order-12 group; no integrality claim from floating LP.
"""
import sys,itertools,numpy as np
from scipy.optimize import linprog
from pathlib import Path
from collections import Counter
from math import ceil
P=list(itertools.permutations(range(3)));pi=list(map(int,'3421056'));ss=list(map(int,'5542230'))
W=list(itertools.product(range(3),repeat=7));I={w:i for i,w in enumerate(W)}
def g(w):
 y=[0]*7
 for i in range(7):y[pi[i]]=P[ss[i]][w[i]]
 return tuple(y)
O=[];seen=set();oid={}
for w in W:
 if w in seen:continue
 o=[];v=w
 while v not in o:o.append(v);v=g(v)
 seen.update(o);oid.update((I[v],len(O)) for v in o);O.append([I[v] for v in o])
B=[]
for w in W:
 b=[I[w]]
 for i in range(7):
  for s in range(3):
   if s!=w[i]:b.append(I[w[:i]+(s,)+w[i+1:]])
 B.append(b)
Q=[o for o in O if all(sum(a!=b for a,b in zip(W[x],W[y]))>=3 for x,y in itertools.combinations(o,2))]
assert len(Q)==108
def solve(J):
 c=[x for j in J for x in Q[j]]
 cov=set(x for y in c for x in B[y]);assert len(cov)==15*len(c)
 eligible=[o for o in O if not set(B[o[0]])&cov]
 assert all(all(not set(B[v])&cov for v in o) for o in eligible)
 # one row per covered-point orbit, one column per candidate orbit
 M=np.zeros((len(O),len(eligible)),dtype=np.int64);wt=np.array(list(map(len,eligible)),dtype=np.int64)
 for j,o in enumerate(eligible):
  for z in B[o[0]]:M[oid[z],j]+=1
  # aggregate constraints imply each individual point inequality by symmetry
  M[:,j]*=len(o)
 rhs=np.array(list(map(len,O)),dtype=np.int64)
 # no upper bounds needed: center's ball contains itself
 r=linprog(-wt,A_ub=M,b_ub=rhs,bounds=(0,None),method='highs')
 assert r.success,r.message
 d=np.maximum(-r.ineqlin.marginals,0)
 # Round upward, then exactly check every dual inequality.
 scale=1000000;D=np.array([ceil(x*scale+1e-8) if x>1e-10 else 0 for x in d],dtype=np.int64)
 target=100-len(c);valid=bool(np.all(D@M>=scale*wt))
 if not valid:
  D+=1;valid=bool(np.all(D@M>=scale*wt))
 assert valid
 upper=int(D@rhs)
 return len(c),sum(wt),target,-r.fun,upper,scale,[(i,int(v)) for i,v in enumerate(D) if v]
seen=set();no=0;total=0
for line in Path(sys.argv[1]).read_text().splitlines():
 if not line.startswith('unresolved'):continue
 J=tuple(map(int,line.split(' words ')[1].strip(',').split(',')))
 if J in seen:continue
 seen.add(J);n,p,t,opt,u,s,cert=solve(J);total+=1;reject=u<s*t;no+=reject
 print('core',J,'need',t,'pool',p,'LP',round(opt,5),'upper',u,'scale',s,'reject',int(reject),'dual',cert,flush=True)
print('TOTAL',total,'rejected',no,flush=True)
