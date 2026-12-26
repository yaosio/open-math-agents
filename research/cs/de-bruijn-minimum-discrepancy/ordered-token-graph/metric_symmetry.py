"""Cyclic symmetry quotient of a metric-box labelled balance graph.
Fix symbol 0, rotate the other q=k-1 letters. A cyclic tournament
box is invariant. Choose one whole arc orbit per word orbit. Exact
aggregated flow implies flow at every actual vertex by symmetry.
A connected quotient lifts to connected actual support because the
root pure-zero vertex is fixed by the group: lift each quotient edge
by rotating its source to the currently reached vertex.
"""
import metric_box as M,ordered_tokens as O
from collections import defaultdict,Counter
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
import numpy as np,time,json,sys

def solve(k,n,timeout):
 t=time.monotonic();q=k-1;M.D=M.matrix(k,n,'cyclic',0);D=M.D
 assert all(D[i][j]==D[(i%q)+1 if i else 0][(j%q)+1 if j else 0]for i in range(k)for j in range(k)), 'box not cyclic symmetric'
 V,E,L=M.box_arcs(k,n);rev=[None]*len(V)
 for a,i in V.items():rev[i]=a
 def rot(a,r):return 0 if not a else 1+(a-1+r)%q
 def rv(i,r):
  x,w=rev[i];y=[0]*k
  for a,b in enumerate(x):y[rot(a,r)]=b
  return V[(tuple(y),tuple(rot(a,r)for a in w))]
 VO=[min(rv(i,r)for r in range(q))for i in range(len(V))];ids={a:i for i,a in enumerate(sorted(set(VO)))}
 Eidx={e:i for i,e in enumerate(E)};seen=set();G=[];LQ=defaultdict(list)
 for i,e in enumerate(E):
  if i in seen:continue
  u,v,w=e;A={Eidx[(rv(u,r),rv(v,r),tuple(rot(a,r)for a in w))]for r in range(q)};seen.update(A);label=min(E[j][2]for j in A);assert len({E[j][2]for j in A})==len(A)
  s,tv=ids[VO[u]],ids[VO[v]];j=len(G);G.append((s,tv,sorted(A)));LQ[label].append(j)
 print('symmetry quotient vertices',len(ids),'arc orbits',len(G),'word orbits',len(LQ),'vs',len(V),len(E),k**n,'sec',round(time.monotonic()-t,3),flush=True)
 m=len(G);nv=len(ids);N=len(LQ);root=G[LQ[(0,)*n][0]][0];rows=[];cols=[];data=[];lo=[];hi=[]
 def row(terms,a,b):
  i=len(lo);lo.append(a);hi.append(b)
  for j,x in terms:
   if x:rows.append(i);cols.append(j);data.append(x)
 inc=defaultdict(list);out=defaultdict(list)
 for i,(u,v,A)in enumerate(G):out[u].append((i,len(A)));inc[v].append((i,len(A)))
 for I in LQ.values():row(((i,1)for i in I),1,1)
 for v in range(nv):row(inc[v]+[(i,-w)for i,w in out[v]],0,0)
 for i in range(m):row(((m+i,1),(i,-N)),-np.inf,0)
 for v in range(nv):
  rhs=-N if v==root else 0;row([(m+i,1)for i,_ in inc[v]]+[(m+i,-1)for i,_ in out[v]]+[(i,-1)for i,_ in inc[v]],rhs,rhs)
 A=coo_matrix((data,(rows,cols)),shape=(len(lo),2*m)).tocsc();c=np.zeros(2*m);integrality=np.zeros(2*m,dtype=int);integrality[:m]=1;ub=np.full(2*m,N,dtype=float);ub[:m]=1
 print('MILP variables',2*m,'rows',len(lo),'nonzeros',A.nnz,flush=True)
 r=milp(c,integrality=integrality,bounds=Bounds(np.zeros(2*m),ub),constraints=LinearConstraint(A,np.array(lo),np.array(hi)),options={'time_limit':timeout,'disp':False})
 print('status',r.status,r.message,'wall',round(time.monotonic()-t,3),flush=True)
 if r.x is None:return
 S=[i for i in range(m)if r.x[i]>.5];assert len(S)==N;edges=[j for i in S for j in G[i][2]];assert len(edges)==k**n and len({E[j][2]for j in edges})==k**n
 adj=defaultdict(list);balance=Counter()
 for j in edges:
  u,v,w=E[j];adj[u].append((v,w[-1]));balance[u]+=1;balance[v]-=1
 assert all(x==0 for x in balance.values());root=E[L[0][0]][0];stack=[(root,None)];tour=[]
 while stack:
  u,a=stack[-1]
  if adj[u]:stack.append(adj[u].pop())
  else:tour.append(stack.pop()[1])
 w=tuple(x for x in reversed(tour)if x is not None);print('Euler component',len(w),'of',k**n,flush=True)
 if len(w)==k**n:print('verified discrepancy',O.verify(w,k,n),flush=True);json.dump(list(w),open(f'metric-symmetric-{k}-{n}.json','w'))
if __name__=='__main__':solve(int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]))
