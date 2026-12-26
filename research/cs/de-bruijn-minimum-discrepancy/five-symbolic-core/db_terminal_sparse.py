"""Terminal-only orbit search; enumerate ternary words rather than 5^n.
Each forced orbit has a representative using three consecutive letters,
and each required boundary neighbor is a single edit of one of those.
No allocation or enumeration over the full 5^n word space.
Finds and validates a connected safe subsystem covering every terminal.
Completion by free-orbit extension is a separate mathematical obligation."""
import sys,time,itertools,json,tempfile,subprocess,os
import numpy as np
from db_reservoir_domains_fast import comps
from db_symbolic_five_core import build
from db_A_pair_gadget import encode,decode
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from pysat.formula import IDPool

def solve(n,budget=40000):
 st=time.perf_counter();k=5;m=5**(n-1)
 F=lambda s:s%m*5+(s//m+1)%5
 core=build(n);cycles=core['cycles'];cp=core['next'];cb=core['buffers'];Q=set(cp)
 B=list(comps(5,5));ix={z:i for i,z in enumerate(B)};nb=len(B)
 Z={ix[tuple(1+(a==0)-(a==d)for a in range(k))]for d in range(k)}
 one=ix[(1,)*5];oid={s:i for i,q in enumerate(cycles)for s in q}
 O=[list(q)for q in cycles];D=[[-1]for q in cycles];Ncore=len(O);forced=[];extra=set()
 def add(s):
  if s in oid:return oid[s]
  o=len(O);q=[s];oid[s]=o;a=F(s)
  while a!=s:
   assert a not in oid;oid[a]=o;q.append(a);a=F(a)
  O.append(q);D.append(sorted(Z));return o
 # Generate every pure or forced orbit by ternary representative.
 # Such an orbit is either already in core or has exactly one buffer.
 for w in itertools.product(range(3),repeat=n):
  s=encode(w)
  if s not in oid:
   o=add(s);forced.append(o);D[o]=[one]
 print('forced',len(forced),'core cycles',Ncore,'sec',round(time.perf_counter()-st,3),flush=True)
 # Equivalent orbit representatives suffice for all ordinary edges.
 # Core boundary must include every variable-buffer cycle's state.
 ps=[5**j for j in range(n)]
 for o in forced:
  s=O[o][0]
  for p in ps:
   a=s//p%5
   for b in range(5):add(s+(b-a)*p)
 for s in Q:
  for b in range(5):extra.add(add(b*m+s%m))
 # Close the free boundary of every potentially non-star orbit. Any
 # neighbor of a nonflexible vertex is already included in the subsystem.
 # Then free-graph connectivity implies greedy extension without needing
 # to inspect any other candidate orbit at search time.
 if os.environ.get('DB_CLOSE_BOUNDARY')=='1':
  for o in list(extra):
   if o<Ncore:continue
   s=O[o][0]
   for p in ps:
    a=s//p%5
    for b in range(5):add(s+(b-a)*p)
 # Restore full domains only at the core boundary.
 forced_set=set(forced)
 for o in extra:
  if o<Ncore or o in forced_set:continue
  H=np.array([[w.count(a) for a in range(5)]for w in (decode(s,n)for s in O[o])],dtype=np.int16)
  J=H+np.roll(H,-1,axis=1)
  D[o]=[i for i,z in enumerate(B) if max(np.max(H,axis=0)+z)<=n and min(np.min(J,axis=0)+np.array(z)+np.roll(z,-1))>=2 and max(np.max(J,axis=0)+np.array(z)+np.roll(z,-1))<=n+2]
  if os.environ.get('DB_BOUNDARY_SINGLE')=='1':D[o]=[i for i in D[o] if sum(abs(v-1)for v in B[i])<=2]
  assert D[o]
 N=len(O);groups=[];owners=[];color=[];ids=np.full((N,nb),-1,np.int32);records=np.empty((len(oid),3),np.int32);si=0
 for o,row in enumerate(D):
  groups.append(np.arange(len(owners),len(owners)+len(row),dtype=np.int32))
  owners.extend([o]*len(row));color.extend(row)
  for c,d in zip(groups[-1],row):
   ids[o,max(d,0)]=c
  for s in O[o]:
   records[si]=(s,o,ix[tuple(cb[s])] if o<Ncore else -1);si+=1
 owners=np.array(owners,dtype=np.int32);color=np.array(color,dtype=np.int32);C=len(owners)
 shift=np.full((nb,5,5),-1,np.int32)
 for i,z in enumerate(B):
  for a,b in itertools.product(range(5),repeat=2):
   t=list(z);t[a]+=1;t[b]-=1
   if t[b]>=0:shift[i,a,b]=ix[tuple(t)]
 print('terminal orbit nodes',N,'sparse states',si,'colors',C,'of',5**n,'sec',round(time.perf_counter()-st,3),flush=True)
 # Release word map: contact construction needs only the sparse records.
 del oid
 with tempfile.TemporaryDirectory(dir='/tmp') as tmp:
  f=tmp+'/in';g=tmp+'/out'
  with open(f,'wb')as h:
   for a in [[m,5,N,nb,C,si],ids,shift,records]:np.asarray(a,dtype=np.int32).tofile(h)
  subprocess.run(['./db_sparse_contacts',f,g],check=True)
  E=np.fromfile(g,dtype=np.int32).reshape(-1,4)
 del records
 src=np.concatenate((E[:,0],E[:,1]));dst=np.concatenate((E[:,1],E[:,0]));ei=np.tile(np.arange(len(E),dtype=np.int32),2)
 idx=np.argsort(src,kind='stable');nbh=dst[idx];eid=ei[idx];off=np.empty(C+1,np.int64);off[0]=0;np.cumsum(np.bincount(src,minlength=C),out=off[1:])
 del src,dst,ei,idx
 def neigh(c):return nbh[off[c]:off[c+1]]
 root=next(i for i,q in enumerate(cycles) if 0 in q);rootcolor=int(groups[root][0])
 reachable=np.zeros(C,np.bool_);q=[rootcolor];reachable[rootcolor]=True
 for c in q:
  for b in neigh(c)[~reachable[neigh(c)]]:
   reachable[b]=True;q.append(int(b))
 missing=[u for u,row in enumerate(groups) if not reachable[row].any()]
 print('reachable colors',len(q),'of',C,'missing',len(missing),'sec',round(time.perf_counter()-st,3),flush=True)
 if missing:return False
 groups=[row[reachable[row]]for row in groups]
 fixed=color<0;pool=IDPool(start_from=C+1)
 with Solver(name='cadical195')as S:
  for u,row in enumerate(groups):
   if u<Ncore:continue
   ls=(row+1).tolist()
   for cl in CardEnc.equals(ls,1,vpool=pool,encoding=EncType.seqcounter).clauses:S.add_clause(cl)
  for c in q:
   a=neigh(c);a=a[reachable[a]]
   if fixed[a].any():continue
   S.add_clause(([] if fixed[c]else[-c-1])+(a+1).tolist())
  sizes=np.array([sum(int(off[c+1]-off[c])for c in row)for row in groups],np.int64);cuts=0
  while S.accum_stats()['conflicts']<budget:
   S.conf_budget(budget-S.accum_stats()['conflicts'])
   ok=S.solve_limited()
   if ok is not True:
    print('UNSAT' if ok is False else 'CAP',cuts,S.accum_stats()['conflicts'],flush=True);return False
   model=np.array(S.get_model()[:C]);sel=(model>0)|fixed;sel&=reachable
   assert np.count_nonzero(sel)==N
   visited=np.zeros(C,np.bool_);visited[rootcolor]=True;order=[rootcolor];parent={}
   for c in order:
    sl=slice(off[c],off[c+1]);a=nbh[sl];ee=eid[sl];keep=sel[a]&~visited[a]
    for b,e in zip(a[keep],ee[keep]):
     if not visited[b]:visited[b]=True;order.append(int(b));parent[int(b)]=(c,int(e))
   if len(order)==N:
    pp=dict(cp);d={s:ix[tuple(z)]for s,z in cb.items()};swaps=[];grown={root}
    for b in order[1:]:
     a,e=parent[b];x,y,s,t=map(int,E[e])
     if a!=x:assert a==y and b==x;s,t=t,s
     o,j=int(owners[a]),int(owners[b]);zz=int(color[b])
     assert o in grown and j not in grown
     if j>=Ncore:
      for v in O[j]:pp[v]=F(v);d[v]=zz
     assert d[t]==shift[d[s],(s//m+1)%5,(t//m+1)%5]
     pp[s],pp[t]=pp[t],pp[s];grown.add(j);swaps.append([s,t])
    # Verify exact single cycle and safety of every selected constant buffer.
    for o in range(Ncore,N):
     z=B[d[O[o][0]]]
     for s in O[o]:
      w=decode(s,n);h=[w.count(a)+z[a]for a in range(5)]
      assert max(h)<=n and all(2<=h[a]+h[(a+1)%5]<=n+2 for a in range(5))
    s=0;seen=set()
    for _ in range(len(pp)):
     assert s not in seen;seen.add(s);t=pp[s]
     assert s%m==t//5 and d[t]==shift[d[s],(s//m+1)%5,t%5];s=t
    assert s==0
    print('CONNECTED TERMINAL SUBSYSTEM',N,len(pp),'cuts',cuts,'conflicts',S.accum_stats()['conflicts'],'sec',round(time.perf_counter()-st,3),flush=True)
    json.dump({'n':n,'core':core,'ordinary':[[O[o][0],list(B[d[O[o][0]]])]for o in range(Ncore,N)],'swaps':swaps},open(f'dbterminal-sparse-{n}-5'+('-single' if os.environ.get('DB_BOUNDARY_SINGLE')=='1' else '')+('-closed' if os.environ.get('DB_CLOSE_BOUNDARY')=='1' else '')+'.json','w'))
    return True
   rem=sel&~visited
   for c0 in np.flatnonzero(rem):
    if not rem[c0]:continue
    q1=[int(c0)];rem[c0]=False
    for c in q1:
     a=neigh(c)
     for b in a[rem[a]]:
      if rem[b]:rem[b]=False;q1.append(int(b))
    obs=np.zeros(N,np.bool_);obs[owners[q1]]=True;side=obs if sizes[obs].sum()<=sizes[~obs].sum()else ~obs;cross=[]
    for u in np.flatnonzero(side):
     for a in groups[u]:
      b=neigh(a);b=b[reachable[b]&~side[owners[b]]]
      if len(b)==0:continue
      g=pool.id();cross.append(g)
      if not fixed[a]:S.add_clause([-g,int(a)+1])
      if not fixed[b].any():S.add_clause([-g]+(b+1).tolist())
    S.add_clause(cross);cuts+=1
   if cuts and cuts%100==0:print('cuts',cuts,'conflicts',S.accum_stats()['conflicts'],flush=True)
 return False

if __name__=='__main__':solve(int(sys.argv[1]),int(sys.argv[2])if len(sys.argv)>2 else 40000)
