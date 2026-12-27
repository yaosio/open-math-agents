"""Exact necessary colored rectangle graph and affine-plane consistency for small histograms.
Positive results here are merely feasible relaxations; caps preserved.
"""
from a49_rect_vertex_patterns import shapes,graphic
from itertools import combinations,combinations_with_replacement,product
from collections import Counter
from math import comb
import json,time

def solve(h,limit=100000):
 r=sorted([i+2 for i,x in enumerate(h)for _ in range(x)],reverse=True);N=len(r);nh=sum(v>=4 for v in r);R=Counter(r)
 opts=[]
 for v,n in R.items():
  T=[]
  for p in shapes(v):
   if sum(p)>N-1 or sum(p[1:])>nh-(v>=4):continue
   if any(p[c-1]>sum(x>=2*c for x in r)-1 for c in range(2,5)if p[c-1]):continue
   T.append(p)
  if not T:return 'UNSAT',0,None
  opts.append((v,list(combinations_with_replacement(T,n))))
 nodes=0
 class Cap(Exception):pass
 def tick():
  nonlocal nodes
  nodes+=1
  if nodes>limit:raise Cap
 def plane_cover(adj,rr,shapes0):
  edges=[(i,j)for i in range(nh)for j in range(i+1,nh)if adj[i][j]]
  ids={e:i for i,e in enumerate(edges)}
  rem=[comb(adj[i][j],2)for i,j in edges];F=[]
  for Q in combinations(range(nh),4):
   if all((i,j) in ids for i,j in combinations(Q,2)):
    E=[ids[e]for e in combinations(Q,2)]
    F.append((sum(1<<i for i in Q),E,min(rr[i]for i in Q)//4))
  inc=[[]for _ in edges]
  for k,(_,E,L)in enumerate(F):
   for e in E:inc[e].append(k)
  P=[0]*len(F);span={0}
  def dfs(span):
   tick()
   if not any(rem):return P[:]
   choices=None
   for i,x in enumerate(rem):
    if not x:continue
    v=[k for k in inc[i]if P[k]<F[k][2] and all(rem[e]>0 for e in F[k][1])]
    if sum(F[k][2]-P[k]for k in v)<x:return None
    if choices is None or len(v)<len(choices):choices=v
   for k in choices:
    M,E,_=F[k]
    S=span|{x^M for x in span}
    if any(x.bit_count()==2 for x in S):continue
    for e in E:rem[e]-=1
    P[k]+=1
    z=dfs(S)
    P[k]-=1
    for e in E:rem[e]+=1
    if z is not None:return z
   return None
  out=dfs(span)
  return out
 def graph(P,rr):
  adj=[[0]*nh for i in range(nh)]
  # Unique edges among all vertices must avoid the already assigned multi-edges.
  # Apply a necessary allowed-neighbor bound at each vertex; no need to solve simple realization.
  def complete():
   tick()
   for i in range(nh):
    if P[i][0]>sum(P[j][0]>0 and (j>=nh or not adj[i][j])for j in range(N)if j!=i):return None
   # For every subset of vertices, optional unique edge degrees must not exceed remaining capacity.
   order=sorted(range(N),key=lambda i:P[i][0],reverse=True)
   for k in range(1,nh+1):
    A=order[:k];B=order[k:];s=sum(P[i][0]for i in A)
    inside=sum(not (i<nh and j<nh and adj[i][j])for i,j in combinations(A,2))
    outside=sum(min(P[j][0],sum(not (i<nh and j<nh and adj[i][j])for i in A))for j in B)
    if s>2*inside+outside:return None
   z=plane_cover(adj,rr,P)
   return adj if z is not None else None
  def color(c):
   if c==1:return complete()
   rem=[P[i][c-1]for i in range(nh)]
   def dfs():
    tick()
    if not any(rem):return color(c-1)
    can={i:[j for j in range(nh)if j!=i and rem[j] and not adj[i][j]]for i,x in enumerate(rem)if x}
    if any(len(v)<rem[i]for i,v in can.items()):return None
    i=min(can,key=lambda i:(comb(len(can[i]),rem[i]),-rem[i]));v=rem[i];rem[i]=0
    for Q in combinations(can[i],v):
     for j in Q:rem[j]-=1;adj[i][j]=adj[j][i]=c
     z=dfs()
     if z is not None:return z
     for j in Q:rem[j]+=1;adj[i][j]=adj[j][i]=0
    rem[i]=v
    return None
   return dfs()
  return color(4)
 try:
  for case in product(*(T for v,T in opts)):
   P=[(v,p)for (v,T),pp in zip(opts,case)for p in pp];P.sort(reverse=True)
   planes=sum(sum(comb(c,2)*p[c-1]for c in range(2,5))//3 for v,p in P)
   if planes%4:continue
   if any(not graphic([p[c-1]for v,p in P if v>=2*c])for c in range(1,5)):continue
   if not graphic([sum(p[1:])for v,p in P if v>=4])or not graphic([sum(p)for v,p in P]):continue
   ps=[p for v,p in P];rr=[v for v,p in P]
   val=graph(ps,rr)
   if val is not None:return 'FEASIBLE',nodes,{'r':rr,'patterns':ps,'adj':val}
 except Cap:return 'CAP',nodes,None
 return 'UNSAT',nodes,None

if __name__=='__main__':
 R=json.load(open('a49-rect-vertex-survivors.json'));out={};start=time.monotonic()
 for s in ['22','18']:
  st=Counter();surv=[]
  for i,h in enumerate(R[s]):
   ok,n,w=solve(h);st[ok]+=1;st['nodes']+=n
   if ok!='UNSAT':surv.append({'h':h,'status':ok,'example':w})
   if i%10==9:print(s,i+1,st,'sec',time.monotonic()-start,flush=True)
  print(s,'FINAL',st,'sec',time.monotonic()-start,flush=True);out[s]=surv
  json.dump(out,open('a49-rect-colored-survivors.json','w'))
