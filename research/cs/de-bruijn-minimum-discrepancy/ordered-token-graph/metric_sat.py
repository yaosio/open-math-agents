"""Exact Boolean encoding of the metric box circulation, with valid
conditional connectivity cuts. Vertex flow equality compares unary
threshold counters, not all subsets of incident edges. SAT positives
are independently replayed. Solver UNSAT is not a checked certificate.
"""
import sys,os,json,time,itertools
sys.path.insert(0,os.path.join(os.path.dirname(__file__),'../alphabet-extension'))
from lift_order3 import z3solve
from lift_general_excursions import CNF2
from metric_extend import extract,extend,states
import metric_box as M,ordered_tokens as O
from collections import defaultdict,Counter

def solve(D,n,ms,maxiter):
 k=len(D);M.D=D;t=time.monotonic();V,E,L=M.box_arcs(k,n);m=len(E);nv=len(V);N=k**n;F=CNF2();X=[F.var()for _ in E]
 # Use reserved literal T as true and -T as false, allowing simplified gates.
 T=F.var();F.add(T)
 def land(a,b):
  if a==T:return b
  if b==T:return a
  if a==-T or b==-T:return -T
  if a==b:return a
  if a==-b:return -T
  z=F.var();F.add(-z,a);F.add(-z,b);F.add(z,-a,-b);return z
 def lor(a,b):return -land(-a,-b)
 def unary(A):
  S=[T]
  for a in A:
   S=[T]+[lor(S[j]if j<len(S)else -T,land(a,S[j-1]))for j in range(1,len(S)+1)]
  return S[1:]
 for I in L:F.one(X[i]for i in I)
 Inc=defaultdict(list);Out=defaultdict(list)
 for i,(u,v,w)in enumerate(E):
  if u!=v:Inc[v].append(X[i]);Out[u].append(X[i])
 for i in range(nv):
  a,b=unary(Inc[i]),unary(Out[i]);q=max(len(a),len(b));a+=(-T,)*(q-len(a));b+=(-T,)*(q-len(b))
  for x,y in zip(a,b):F.add(-x,y);F.add(x,-y)
 print('SAT arcs',m,'vertices',nv,'variables',F.n,'clauses',len(F.cl),'build',round(time.monotonic()-t,3),flush=True)
 root=E[L[0][0]][0];idx={w:i for i,w in enumerate(itertools.product(range(k),repeat=n))};seen=set()
 for step in range(maxiter):
  s=time.monotonic();r,model=z3solve(F,X,ms);print('iter',step,'result',r,'seconds',round(time.monotonic()-s,3),'total',round(time.monotonic()-t,3),'clauses',len(F.cl),flush=True)
  if r!=1:return
  sel=[i for i,x in enumerate(X)if x in model];assert len(sel)==N and len({E[i][2]for i in sel})==N
  bal=Counter();par={}
  def rr(x):
   if x not in par:par[x]=x
   while par[x]!=x:par[x]=par[par[x]];x=par[x]
   return x
  for j in sel:
   u,v,w=E[j];bal[u]+=1;bal[v]-=1;a,b=rr(u),rr(v)
   if a!=b:par[a]=b
  assert all(x==0 for x in bal.values());S=defaultdict(set);A=defaultdict(list)
  for v in par:S[rr(v)].add(v)
  for j in sel:A[rr(E[j][0])].append(j)
  rt=rr(root);print('components',len(S),'root',len(A[rt]),'largest',max(map(len,A.values())),flush=True)
  if len(S)==1:
   adj=defaultdict(list)
   for j in sel:u,v,w=E[j];adj[u].append((v,w[-1]))
   P=[(root,None)];tour=[]
   while P:
    u,a=P[-1]
    if adj[u]:P.append(adj[u].pop())
    else:tour.append(P.pop()[1])
   w=tuple(x for x in reversed(tour)if x is not None);assert len(w)==N;print('SUCCESS',O.verify(w,k,n),flush=True);json.dump(list(w),open(f'metric-sat-{k}-{n}.json','w'));return
  added=0
  for c,vert in S.items():
   if c==rt:continue
   j=min(A[c],key=lambda i:len(L[idx[E[i][2]]]))
   # Conditional cut: if label w chooses any internal edge,
   # at least one selected arc must leave this vertex set.
   w=E[j][2];out=tuple(sorted(X[i]for i,(u,v,_)in enumerate(E)if u in vert and v not in vert))
   for i in L[idx[w]]:
    u,v,_=E[i]
    if u in vert and v in vert:
     clause=(-X[i],)+out
     if clause not in seen:seen.add(clause);F.add(*clause);added+=1
  print('added valid cuts',added,flush=True)
  if not added:return
if __name__=='__main__':
 f=sys.argv[1];n=int(sys.argv[2]);d=extract(f,n);S=sorted((states(D,n),a,D)for a,D in extend(d,n));i=int(sys.argv[3]);s,a,D=S[i];print('metric extension',i,'states',s,'a',a,flush=True);solve(D,n,int(sys.argv[4]),int(sys.argv[5]))
