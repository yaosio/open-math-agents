"""Connectivity cuts instead of flow variables, with optional partial
cyclic symmetry. Whole arc orbits are used only for labels not involving
0; labels involving 0 may choose individual arcs. This breaks the exact
mod-q obstruction of a fully symmetric selection (the unique pure-zero
arc leaves one fixed vertex and enters another).
Every cut is a necessary condition: if a particular word's selected arc
lies wholly in a component away from the fixed root, a selected arc must
leave that component. A positive Euler tour is checked independently.
"""
import metric_box as M, ordered_tokens as O
from collections import defaultdict,Counter
from scipy.optimize import milp,Bounds,LinearConstraint
from scipy.sparse import coo_matrix
import numpy as np,time,json,sys

def solve(k,n,kind,seed,partial,timeout,maxiter,custom=None):
 start=time.monotonic();M.D=custom if custom is not None else M.matrix(k,n,kind,seed);D=M.D;V,E,L=M.box_arcs(k,n);q=k-1
 rev=[None]*len(V)
 for a,i in V.items():rev[i]=a
 idx={e:i for i,e in enumerate(E)}
 def rot(a,r):return 0 if not a else 1+(a-1+r)%q
 def rv(i,r):
  x,w=rev[i];y=[0]*k
  for a,b in enumerate(x):y[rot(a,r)]=b
  return V[(tuple(y),tuple(rot(a,r)for a in w))]
 G=[];gid={}
 for i,(u,v,w) in enumerate(E):
  if i in gid:continue
  if partial and 0 not in w:
   A={idx[rv(u,r),rv(v,r),tuple(rot(a,r)for a in w)]for r in range(q)}
  else:A={i}
  j=len(G);G.append(sorted(A))
  for a in A:gid[a]=j
 m=len(G);N=k**n;root=E[L[0][0]][0];R=[];lo=[];hi=[];seen=set()
 def row(c,a,b):
  z=tuple(sorted((i,x)for i,x in c.items()if x));sig=(z,a,b)
  if sig in seen:return False
  seen.add(sig);R.append(z);lo.append(a);hi.append(b);return True
 for I in L:row(Counter(gid[i]for i in I),1,1)
 F=defaultdict(Counter)
 for i,(u,v,w)in enumerate(E):F[u][gid[i]]-=1;F[v][gid[i]]+=1
 for c in F.values():row(c,0,0)
 print('grouped variables',m,'actual arcs',len(E),'base rows',len(R),'partial',partial,flush=True)
 def comp(sel):
  par={}
  def rootf(x):
   if x not in par:par[x]=x
   while par[x]!=x:par[x]=par[par[x]];x=par[x]
   return x
  for j in sel:
   u,v,w=E[j];a,b=rootf(u),rootf(v)
   if a!=b:par[a]=b
  S=defaultdict(set);A=defaultdict(list)
  for x in par:S[rootf(x)].add(x)
  for j in sel:A[rootf(E[j][0])].append(j)
  return rootf(root),S,A
 for step in range(maxiter):
  rr=[];cc=[];dd=[]
  for i,z in enumerate(R):
   for j,x in z:rr.append(i);cc.append(j);dd.append(x)
  A=coo_matrix((dd,(rr,cc)),shape=(len(R),m)).tocsc();t=time.monotonic()
  r=milp(np.zeros(m),integrality=np.ones(m),bounds=Bounds(0,1),constraints=LinearConstraint(A,np.array(lo),np.array(hi)),options={'time_limit':timeout,'disp':False})
  print('iter',step,'status',r.status,'seconds',round(time.monotonic()-t,3),'total',round(time.monotonic()-start,3),'rows',len(R),flush=True)
  if r.x is None:return
  sel=[j for i in range(m)if r.x[i]>.5 for j in G[i]];assert len(sel)==N and len({E[j][2]for j in sel})==N
  balance=Counter()
  for j in sel:u,v,_=E[j];balance[u]+=1;balance[v]-=1
  assert all(x==0 for x in balance.values());rt,S,C=comp(sel);print('components',len(S),'largest',max(map(len,C.values())),'root',len(C[rt]),flush=True)
  if len(S)==1:
   adj=defaultdict(list)
   for i in sel:u,v,w=E[i];adj[u].append((v,w[-1]))
   stack=[(root,None)];tour=[]
   while stack:
    u,a=stack[-1]
    if adj[u]:stack.append(adj[u].pop())
    else:tour.append(stack.pop()[1])
   w=tuple(a for a in reversed(tour)if a is not None);assert len(w)==N;print('SUCCESS discrepancy',O.verify(w,k,n),flush=True);json.dump(list(w),open(f'metric-cut-{k}-{n}-{kind}-{seed}-{int(partial)}.json','w'));return
  labelindex={w:i for i,w in enumerate(__import__('itertools').product(range(k),repeat=n))};new=0
  for c,vert in S.items():
   if c==rt:continue
   # Pick a label with the fewest outside alternatives. The cut is
   # conditional on that word's selected edge remaining inside.
   j=min(C[c],key=lambda j:len(L[labelindex[E[j][2]]]))
   w=E[j][2];rhs=L[labelindex[w]];coeff=Counter(gid[i]for i,(u,v,_)in enumerate(E)if u in vert and v not in vert)
   for i in rhs:
    u,v,_=E[i]
    if u in vert and v in vert:coeff[gid[i]]-=1
   new+=row(coeff,0,np.inf)
  print('new valid cuts',new,flush=True)
  if not new:return
if __name__=='__main__':solve(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]),bool(int(sys.argv[5])),float(sys.argv[6]),int(sys.argv[7]))
