"""One unrestricted SAT model with exact geometry, both-center support counts and complete <=6 atlas."""
from cnf_counter import CNF
import json,sys,itertools
from collections import defaultdict
from pathlib import Path
sys.setrecursionlimit(10000)
base=Path('/tmp/a373-two-center-board')
data=json.load(open(str(base)+'.slots'));cats=data['cats'];slots=data['slots'];D=defaultdict(list)
for k,x,sg in slots:D[k].append(x)
xs=[x for k,x,sg in slots];t=Path(str(base)+'.sign.cnf').read_text().splitlines();sn=int(t[0].split()[2])
C=CNF(sn)
for ss in D.values():
 for x,y in zip(ss,ss[1:]):C.add(-y,x)
# Necessary pair maximum distances; exact atlas handles all larger minimal local obstructions <=6.
for (a,x,g),(b,y,h) in itertools.combinations(slots,2):
 p,u,*_=cats[a];q,v,*_=cats[b]
 if sum(i!=j for i,j in zip(p,q))+(u|v).bit_count()<3:C.add(-x,-y)
C.exact_groups(list(D.values()),98)
BC={3:2,4:2,5:4,6:8,7:16}
G=[{},{}];keys=[s for s in range(128) if s.bit_count()>=3]
for h in range(2):
 for s in keys:
  z=[x for k,x,sg in slots if cats[k][2+h]==s];n=min(BC[s.bit_count()],len(z)+int(s==7))
  if s==7:z=[C.true]+z
  C.atmost(z,n);G[h][s]=[C.count(z,j) for j in range(1,n+1)]
C.add(C.count([x for k,x,sg in slots if cats[k][2].bit_count()==3],13))
C.add(C.count([x for k,x,sg in slots for h in range(2) if cats[k][2+h].bit_count()==3],25))
# All exact local minimal no-goods (anchor-compatible thresholds).
for q in json.load(open('/tmp/a373-local-atlas6-clauses.json')):C.add(*[-x for x in q])
# Necessary global and local support constraints, exact counts on each center.
mode=sys.argv[1] if len(sys.argv)>1 else 'board'
data=json.load(open('/tmp/a373-unrestricted-occupancy.json'))
for h in range(2):
 g=G[h]
 # Only cheap support bounds, not >3,700 redundant sequential counters.
 # Global coordinate counts follow publication A3(6,3)<=38.
 for i in range(7):
  non=[x for s,ss in g.items() if s>>i&1 for x in ss]
  zero=[x for s,ss in g.items() if not(s>>i&1) for x in ss]
  C.add(C.count(zero,23));C.atmost(zero,37)
 for v,vs in g.items():
  w=v.bit_count()
  if w==5 and len(vs)>=3:
   for u,us in g.items():
    if u.bit_count()==6 and u&v==v:
     if len(us)>=6:C.add(-vs[2],-us[5])
     if len(vs)>=4 and len(us)>=5:C.add(-vs[3],-us[4])
  if w==6:
   for u,us in g.items():
    if u.bit_count()==5 and u&v==u:
     for k in range(5,min(8,len(vs))+1):
      if len(us)>=9-k:C.add(-vs[k-1],-us[8-k])
   us=g[127]
   for k,lim in [(5,11),(6,10),(7,9),(8,8)]:
    if len(vs)>=k and len(us)>lim:C.add(-vs[k-1],-us[lim])
# Prefix triple groups, pairwise adjacent groups, and high fiber cap.
P={}
for p in itertools.product(range(3),repeat=3):
 z=[x for k,x,sg in slots if tuple(cats[k][0])==p]
 if p in [(0,0,0),(1,1,1)]:z=[C.true]+z
 C.atmost(z,9);P[p]=[C.count(z,k) for k in range(1,min(9,len(z))+1)]
for p,q in itertools.combinations(P,2):
 if sum(a!=b for a,b in zip(p,q))!=1:continue
 u,v=P[p],P[q];C.atmost(u+v,12)
 for a in range(7,min(9,len(u))+1):
  b=9-a
  if len(v)>b:C.add(-u[a-1],-v[b])
 for a in range(7,min(9,len(v))+1):
  b=9-a
  if len(u)>b:C.add(-v[a-1],-u[b])
fn=Path(f'/tmp/a373-two-center-localmaster-{mode}.cnf')
# Geometry constraints already present; append.
cl=[' '.join(map(str,q))+' 0' for q in C.C]
fn.write_text(f'p cnf {C.n} {len(cl)}\n'+'\n'.join(cl)+'\n')
print('direct SAT vars',C.n,'clauses',len(cl),flush=True)
