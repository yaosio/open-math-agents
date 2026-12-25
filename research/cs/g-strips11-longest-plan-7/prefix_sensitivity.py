"""Exact prefix-preservation cuts and allowed-continuation graph bounds.
State is (selected actions A, current x), prefix length t=d_A(0,x).
F/R are forward distance from 0, backward distance to x under A.
Any optional rule inducing u->v with F(u)+1+R(v)<t cannot be selected:
it creates a strict shortcut using the new action only once.
All future states must have current F>t, except x itself. In the supergraph
of all not-yet-forbidden rules on these vertices, a continuation is simple.
Weighted longest path in SCC condensation bounds its possible length.
"""
import collections,time,random
from rank_sat import BASE,bfs
from cube_path_pruning import path_from,reverse_dist
def bounds(n,A,x):
 N=1<<n;F,_,_=bfs(n,A);t=F[x];R=reverse_dist(n,A,x)
 bad=[0]*(2*n)
 for u,f in F.items():
  for i in range(n):
   v=u^(1<<i);r=R.get(v)
   if r is not None and f+1+r<t:bad[2*i+(v>>i&1)]|=1<<u
 T=[sum(1<<s for s in range(N)if(s>>(p//2)&1)==p%2)for p in range(2*n)]
 allowed={(p,e)for p in range(2*n)for e in range(2*n)if p!=e and not(T[p]&T[e^1]&bad[e])}
 assert A<=allowed
 eligible={u for u in range(N)if F.get(u,N)>t}|{x}
 G={u:[]for u in eligible};back={u:[]for u in eligible}
 M=[0]*(2*n)
 for p,e in allowed:M[e]|=T[p]&T[e^1]
 for u in eligible:
  for j in range(n):
   v=u^(1<<j);e=2*j+(v>>j&1)
   if v in eligible and(M[e]>>u&1):G[u].append(v);back[v].append(u)
 seen={x};q=[x]
 for u in q:
  for v in G[u]:
   if v not in seen:seen.add(v);q.append(v)
 # Kosaraju restricted to reachable component graph.
 order=[];vis=set()
 def dfs(u):
  vis.add(u)
  for v in G[u]:
   if v in seen and v not in vis:dfs(v)
  order.append(u)
 dfs(x);comp={};sizes=[]
 def rev(u,i):
  comp[u]=i;sizes[i]+=1
  for v in back[u]:
   if v in seen and v not in comp:rev(v,i)
 for u in reversed(order):
  if u not in comp:sizes.append(0);rev(u,len(sizes)-1)
 dag=[set()for _ in sizes]
 for u in seen:
  for v in G[u]:
   if v in seen and comp[u]!=comp[v]:dag[comp[u]].add(comp[v])
 memo={}
 def longest(i):
  if i not in memo:memo[i]=sizes[i]+max((longest(j)for j in dag[i]),default=0)
  return memo[i]
 return t,len(allowed),t+len(eligible)-1,t+len(seen)-1,t+longest(comp[x])-1
if __name__=='__main__':
 t=time.monotonic();path=path_from(BASE,7);A=set();x=0
 print('prefix/allowed/countUB/reachUB/SCC-UB')
 for i,(u,v,p,e)in enumerate(path):
  A.add((p,e));x=v
  q=bounds(7,A,x);assert q[0]==i+1 and q[-1]>=50
  if i%5==4 or i>=45:print(q)
 print('paper complete, seconds',time.monotonic()-t)
 rng=random.Random(91);cnt=0;improved=0;strict=0
 for n in range(3,8):
  U=[(p,e)for p in range(2*n)for e in range(2*n)if p!=e]
  for _ in range(40):
   full={a for a in U if rng.random()<rng.uniform(.03,.3)};path=path_from(full,n);a=set()
   for i,(u,v,p,e)in enumerate(path):
    a.add((p,e));q=bounds(n,a,v);assert q[-1]>=len(path)
    cnt+=1;improved+=q[3]<q[2];strict+=q[4]<q[3]
 print('verified',cnt,'shortest prefixes, reach improvement',improved,'extra SCC improvement',strict)
