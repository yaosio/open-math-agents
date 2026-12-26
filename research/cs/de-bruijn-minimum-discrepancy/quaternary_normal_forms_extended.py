import itertools,json,collections
import sys;sys.setrecursionlimit(10000)
R=json.load(open('quaternary-local-gadgets-extended.json'))
for C in range(4):
 good={k.split(':')[0]for k in R if int(k.split(':')[1])==C}
 m=max(map(len,good))-1
 V=[''.join(x)for x in itertools.product('01',repeat=m)]
 S=set(V);G={v:[]for v in V};rev={v:[]for v in V}
 for v in V:
  for a in '01':
   w=v+a
   if not any(w.endswith(g)for g in good):
    t=w[1:];G[v].append(t);rev[t].append(v)
 # trim nodes unable to be on any directed cycle. SCC via mutual reachability
 seen=set();order=[]
 def dfs(v):
  seen.add(v)
  for w in G[v]:
   if w not in seen:dfs(w)
  order.append(v)
 for v in V:
  if v not in seen:dfs(v)
 seen=set();parts=[]
 def df2(v,C):
  seen.add(v);C.append(v)
  for w in rev[v]:
   if w not in seen:df2(w,C)
 for v in order[::-1]:
  if v not in seen:
   T=[];df2(v,T);parts.append(T)
 nontrivial=[q for q in parts if len(q)>1 or any(v in G[v]for v in q)]
 print('C',C,'nodes',len(V),'edges',sum(map(len,G.values())),'SCC cyclic sizes',[len(q)for q in nontrivial],flush=True)
 for q in nontrivial:
  print('cyc',q[:20],flush=True)
