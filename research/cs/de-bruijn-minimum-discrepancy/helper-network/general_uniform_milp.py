"""Bounded order-four quotient circulation pilot, exact verification of any
positive result. Connected support + total phase voltage divisible by k.
Solver failures are not certified negative results."""
from general_uniform_graph import build
from agent_uniform_contact import direct
from collections import Counter,defaultdict
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix,vstack
import numpy as np,time,json
def solve(k,n,c,cap=15):
 h,V,E,root=build(k,n,c,True);m=len(E);L=k**(n-1);nv=len(V)+L+1
 rows=[];cols=[];vals=[]
 for i,(s,t,l,w)in enumerate(E):
  rows.extend((V[s],V[t],len(V)+l,nv-1));cols.extend((i,i,i,i));vals.extend((1,-1,1,w))
 rows.append(nv-1);cols.append(m);vals.append(-k)
 A=coo_matrix((vals,(rows,cols)),shape=(nv,m+1)).tocsc();rhs=[0]*len(V)+[1]*L+[0];lb=rhs[:];ub=rhs[:]
 start=time.monotonic();cuts=0
 while time.monotonic()-start<cap:
  r=milp(np.zeros(m+1),integrality=np.ones(m+1),bounds=Bounds(0,[1]*m+[L]),constraints=LinearConstraint(A,lb,ub),options={'time_limit':max(.1,cap-(time.monotonic()-start))})
  print(k,n,c,'status',r.status,'cut',cuts,'time',round(time.monotonic()-start,3),flush=True)
  if r.x is None:return
  Es=[e for e,x in zip(E,r.x[:m])if x>.5]
  assert len(Es)==L and len({l for s,t,l,w in Es})==L and sum(w for s,t,l,w in Es)%k==0 
  assert Counter(s for s,t,l,w in Es)==Counter(t for s,t,l,w in Es)
  G=defaultdict(set)
  for s,t,l,w in Es:G[s].add(t);G[t].add(s)
  components=[];seen=set()
  for s in G:
   if s in seen:continue
   C={s};Q=[s]
   for v in Q:
    for u in G[v]:
     if u not in C:C.add(u);Q.append(u)
   seen|=C;components.append(C)
  if len(components)==1:
   adj=defaultdict(list)
   for s,t,l,w in Es:adj[s].append((t,w))
   path=[];Q=[(root,None)]
   while Q:
    s,_=Q[-1]
    if adj[s]:
     t,w=adj[s].pop();Q.append((t,w))
    else:path.append(Q.pop())
   path=path[::-1];assert len(path)==L+1;W=[];phase=0
   for _,w in path[1:]:W.append(phase);phase=(phase+w)%k
   assert phase==0 and W[:n]==[0]*n and Counter(W)=={i:L//k for i in range(k)}
   d=direct(W,k,n);print('connected candidate',d.keys(),flush=True)
   if 'S'in d:json.dump({'k':k,'n':n,'W':W,**d},open(f'general-uniform-{k}-{n}-{c}-witness.json','w'))
   return
  for C in components:
   if root in C:continue
   a=[-1 if s in C and t in C else L if s in C and t not in C else 0 for s,t,l,w in E]+[0]
   A=vstack([A,coo_matrix([a])]).tocsc();lb.append(0);ub.append(np.inf);cuts+=1
if __name__=='__main__':
 for c in (1,2):solve(6,4,c)
