"""Exact incremental guard/edge SAT. Each short current route is excluded
by a clause on whole edges (OR guards), or compact shortest-DAG cut.
Unreachable cut is over possible actions crossing forward/backward cut.
UNSAT is exact for fixed goal and structural assumptions, timeout unknown.
"""
from cut_cegis import Cube
from rank_sat import BASE,bfs
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
from pathlib import Path
import sys,random,time,collections,os
n=int(sys.argv[1]);L=int(sys.argv[2]);g=int(sys.argv[3]);seconds=float(sys.argv[4]);mode=sys.argv[5] if len(sys.argv)>5 else 'dag'
C=Cube(n);V=IDPool(start_from=len(C.A)+1);F=[];E={}
for u in range(C.N):
 for i in range(n):
  v=u^(1<<i);e=2*i+(v>>i&1);z=V.id(('edge',u,v));E[u,v]=z
  mask=[j+1 for j,(p,ee)in enumerate(C.A)if ee==e and (C.SM[j]>>u&1)]
  F.append([-z]+mask);F.extend([[-j,z]for j in mask])
# Effective-guard canonical form: if both signs of any variable appear,
# replace by unconditional own-opposite literal.
for e in range(2*n):
 u=C.ids[e^1,e]
 for j in range(n):
  if j==e//2:continue
  a,b=C.ids[2*j,e],C.ids[2*j+1,e];F.extend([[-u,-a],[-u,-b],[-a,-b]])
M={3:3,4:7,5:15,6:29,7:39}
if L>M[n]:
 for i in range(n):
  F.append([C.ids[p,2*i+1]for p in range(2*n)if p!=2*i+1])
  if not(g>>i&1):F.append([C.ids[p,2*i]for p in range(2*n)if p!=2*i])
# At least k reset directions by hypercube block bound.
k=next(k for k in range(n+1)if (n-k+1)*2**k-1>=L)
R=[]
for i in range(n):
 z=V.id(('reset',i));R.append(z);vv=[C.ids[p,2*i]for p in range(2*n)if p!=2*i];F.append([-z]+vv);F.extend([[-r,z]for r in vv])
F.extend(CardEnc.atleast(R,k,vpool=V,encoding=EncType.seqcounter).clauses)
guide=None
if n==7:
 f=Path(f'guide-fw-{g.bit_count()}.rules')
 if f.exists():guide={tuple(map(int,x.split()))for x in f.read_text().splitlines()}
if n==6 and g==7:
 f=Path('twofront-control-6.txt')
 if f.exists():guide={tuple(map(int,x.split()))for x in f.read_text().splitlines()}
# Guide only as a phase preference.
rng=random.Random(512);start=time.monotonic();best=-1;it=0;stat=collections.Counter();report=start+10
with Solver(name='cadical195',bootstrap_with=F) as s:
 if guide:s.set_phases([i+1 if a in guide else -(i+1)for i,a in enumerate(C.A)])
 while time.monotonic()-start<seconds:
  if not s.solve():print('UNSAT',it,stat,'seconds',time.monotonic()-start,flush=True);break
  it+=1;act={v-1 for v in s.get_model()if 1<=v<=len(C.A)};m=C.masks(act);ls,reach=C.layers(m,stop=g)
  if not(reach>>g&1):
   stat['unreachable']+=1;s.add_clause(C.cut(reach));s.add_clause(C.cut(C.layers(m,g,True)[1],True))
  else:
   d=len(ls)-1
   if d>best:best=d;print('BEST',best,'models',it,'seconds',time.monotonic()-start,flush=True)
   if d>=L:
    name=f'answer-edge-cegis-{n}-{g}.txt';C.emit(act,g,d,name);print('FOUND',name,flush=True);break
   stat['short']+=1
   # Compute all shortest-path DAG arcs, then either add compact
   # reachability clauses or sample edge-level shortest path cuts.
   dag={g};arcs=[]
   for j in range(d-1,-1,-1):
    nd=set()
    for v in dag:
     for i in range(n):
      u=v^(1<<i);e=2*i+(v>>i&1)
      if ls[j]>>u&1 and m[e]>>u&1:arcs.append((u,v));nd.add(u)
    dag=nd
   if mode=='dag':
    # Auxiliary bool for each vertex in this layered shortest-path DAG.
    ids={u:V.id(('DAG',it,u))for a in arcs for u in a}
    s.add_clause([ids[0]]);s.add_clause([-ids[g]])
    for u,v in arcs:s.add_clause([-ids[u],-E[u,v],ids[v]])
    stat['dag arcs']+=len(arcs)
   else:
    inc=collections.defaultdict(list)
    for u,v in arcs:inc[v].append(u)
    seen=set()
    for _ in range(16):
     v=g;c=[]
     while v:
      u=rng.choice(inc[v]);c.append(-E[u,v]);v=u
     t=tuple(sorted(c))
     if t not in seen:s.add_clause(c);seen.add(t)
    stat['edge cuts']+=len(seen)
  if time.monotonic()>report:print('PROGRESS',it,stat,'best',best,'seconds',time.monotonic()-start,flush=True);report=time.monotonic()+10
 else:print('UNKNOWN time',it,stat,'best',best,flush=True)
