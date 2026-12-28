"""Exact signed arrangement -> spherical face-incidence -> ternary-flow SAT.
Triangle contraction is equality of three orientation bits, not a heuristic."""
from carrier_order import *
from collections import defaultdict,Counter,deque

def face_data(z):
 P,E=ordered_graph(z);n=len(z);p=[cross(z[i],z[j]) for i,j in P];m=[]
 for k,v in enumerate(p):
  a,b=P[k];m.append(sum((1<<i) for i in range(n) if i not in (a,b) and dot(z[i],v)>0))
 allbits=(1<<n)-1;faces=defaultdict(list);arcs=[]
 for u,v,s in E:
  i=next(iter(set(P[u])&set(P[v])));a,b=P[u];c,d=P[v];zu=(1<<a)|(1<<b);zv=(1<<c)|(1<<d)
  for t in (0,1):
   qt=t^s;pu=m[u] if not t else allbits^zu^m[u];pv=m[v] if not qt else allbits^zv^m[v]
   base=(pu|pv)&~(1<<i);assert (pu^pv)&~(zu|zv)==0
   f0=base;f1=base|(1<<i);e=len(arcs)
   faces[f0].append(e);faces[f1].append(e)
   # The positive halfspace lies on the left iff cross(pu,pv) aligns with normal.
   positiveleft=dot(cross(p[u],p[v]),z[i])>0;positiveleft^=bool(t^qt)
   blackpositive=f1.bit_count()%2==0
   a0,b0=2*u+t,2*v+qt
   arcs.append((a0,b0) if positiveleft==blackpositive else (b0,a0))
 assert len(faces)==len(P)*2+2 and all(len(es)>=3 for es in faces.values())
 assert sum(map(len,faces.values()))==2*len(arcs)
 # Every face is a directed simple cycle in its orientation. An independent
 # orientation check; the black/white sign only reverses the cycle.
 for es in faces.values():
  tails=Counter(arcs[e][0] for e in es);heads=Counter(arcs[e][1] for e in es)
  assert tails==heads and all(x==1 for x in tails.values())
  nxt={arcs[e][0]:arcs[e][1] for e in es};start=arcs[es[0]][0];v=start;seen=set()
  while v not in seen:seen.add(v);v=nxt[v]
  assert v==start and len(seen)==len(es)
 return P,E,arcs,faces

def flow_sat(z,contract=True,budget=100000):
 t=time.perf_counter();P,E,arcs,F=face_data(z);m=len(arcs);parents=list(range(m));n=2*len(P)
 def find(x):
  while parents[x]!=x:parents[x]=parents[parents[x]];x=parents[x]
  return x
 def union(x,y):
  a,b=find(x),find(y);parents[b]=a
 if contract:
  for es in F.values():
   if len(es)==3:
    union(es[0],es[1]);union(es[0],es[2])
 roots={r:i+1 for i,r in enumerate(sorted({find(x) for x in range(m)}))};idx=[roots[find(x)] for x in range(m)];clauses=[];fresh=len(roots)
 for es in F.values():
  w=Counter(idx[e] for e in es);r=2*len(es)%3;w={i:a%3 for i,a in w.items() if a%3};vs=sorted(w)
  if len(vs)<=12:
   for bits in I.product((0,1),repeat=len(vs)):
    if sum(w[i]*b for i,b in zip(vs,bits))%3!=r:clauses.append([(-i if b else i) for i,b in zip(vs,bits)])
  else:
   # Exactly-one remainder automaton: avoid exponential clauses for large faces.
   state=None
   for i in vs:
    q=[fresh+1,fresh+2,fresh+3];fresh+=3;clauses.append(q);clauses.extend([-a,-b] for a,b in I.combinations(q,2))
    if state is None:clauses.extend([[i,q[0]],[-i,q[w[i]]]])
    else:
     for a in range(3):
      clauses.append([-state[a],i,q[a]]);clauses.append([-state[a],-i,q[(a+w[i])%3]])
    state=q
   clauses.append([state[r]])
 clauses.append([-idx[0]])
 with Solver(name='cadical195',bootstrap_with=clauses) as slv:
  slv.conf_budget(budget);ans=slv.solve_limited();model=set(slv.get_model()) if ans else None;stats=slv.accum_stats()
 color=None
 if model:
  adj=[[] for _ in range(n)]
  for e,(u,v) in enumerate(arcs):
   delta=(-1 if idx[e] in model else 1);adj[u].append((v,delta));adj[v].append((u,-delta))
  color=[None]*n;color[0]=0;queue=deque([0])
  while queue:
   u=queue.popleft()
   for v,d in adj[u]:
    a=(color[u]+d)%3
    if color[v] is None:color[v]=a;queue.append(v)
    else:assert color[v]==a, (u,v,color[u],color[v],d)
  assert None not in color and all(color[2*u+t]!=color[2*v+(t^s)] for u,v,s in E for t in (0,1))
 return {'answer':ans,'vars':fresh,'roots':len(roots),'clauses':len(clauses),'face_sizes':dict(sorted(Counter(map(len,F.values())).items())),'seconds':time.perf_counter()-t,'stats':stats,'coloring':color}
if __name__=='__main__':
 z=json.load(open(sys.argv[1]))['integer_normals'];P,E=ordered_graph(z)
 for contract in (False,True):
  r=flow_sat(z,contract);print(contract,{k:v for k,v in r.items() if k!='coloring'},flush=True)
  if r['answer']: print('coloring',r['coloring'],flush=True)
