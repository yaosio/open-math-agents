"""Complete minimal abstract two-color obstruction enumeration without a 3^21 table."""
from itertools import product,combinations,permutations
from pathlib import Path
from cnf_counter import CNF
import sys,json,time,subprocess
k=int(sys.argv[1]);lim=int(sys.argv[2]);iterations=int(sys.argv[3]);E=list(combinations(range(k),2));m=len(E);ix={e:i for i,e in enumerate(E)}
part=sorted({sum(1<<j for j,(a,b) in enumerate(E) if p[a]!=p[b]) for p in product(range(3),repeat=k)})
S=[tuple(q) for q in json.load(open(f'/tmp/a373-suffix{k}-maximal.json'))];print('partitions',len(part),'suffix signatures',len(S),flush=True)
# Build exact obstruction CNF; each actual suffix pair must fail at least one demand.
clauses=set()
for a,b in S:
 q=tuple(2*i+1 if not a>>i&1 else 2*i+2 for i in range(m) if not b>>i&1)
 clauses.add(q)
for i in range(m):clauses.add((-(2*i+2),2*i+1))
B1=[sum(1<<j for j,(a,b) in enumerate(S) if a>>i&1) for i in range(m)]
B2=[sum(1<<j for j,(a,b) in enumerate(S) if b>>i&1) for i in range(m)]
ALL=(1<<len(S))-1
def possible(q):
 mask=ALL
 for i,d in enumerate(q):
  if d:mask &= B1[i] if d==1 else B2[i]
  if not mask:return False
 return True
# Permanently block all patterns containing a smaller-row minimal demand.
def block(q):return tuple(-(2*i+d) for i,d in enumerate(q) if d)
maps=[tuple(ix[tuple(sorted((p[a],p[b])))] for a,b in E) for p in permutations(range(k))]
def orbit(q):
 return {tuple(q[j] for j in p) for p in maps}
for l in open('/tmp/a373-projected-abstract-atlas.txt'):
 u,*d=map(int,l.split())
 if u>=k:continue
 ee=list(combinations(range(u),2));q=[0]*m
 for (a,b),x in zip(ee,d):q[ix[a,b]]=x
 clauses.update(block(r) for r in orbit(q))
# Require a genuine embedding as 5 ternary coordinates and prefix points distinct.
G=CNF(2*m);Y=[[[G.var() for _ in range(3)] for _ in range(5)] for _ in range(k)];ed=[[] for _ in range(k)]
for i in range(k):
 for row in Y[i]:
  G.add(*row)
  for x,y in combinations(row,2):G.add(-x,-y)
for row in Y[0]:G.add(row[0])
for i,(a,b) in enumerate(E):
 zz=[]
 for j in range(5):
  z=G.var();zz.append(z)
  for x,y in product(range(3),repeat=2):G.add(-Y[a][j][x],-Y[b][j][y],z if x!=y else -z)
 G.add(*zz)
 for x,y in combinations(zz,2):G.add(-(2*i+2),-x,-y)
 for x,y,z in combinations(zz,3):G.add(-(2*i+1),-x,-y,-z)
 ee=-G.count(zz,2);ed[a].append(ee);ed[b].append(ee)
for row in ed:G.atmost(row,4)
# Prefix column/label symmetry left to solver, no loss of any demand pattern.
# Minimal-demand conditions: if a vertex can always be colored after
# the rest, it cannot occur in an edge-minimal obstruction.
for a in range(k):
 rr=[ix[tuple(sorted((a,b)))] for b in range(k) if a!=b]
 L1=[2*i+1 for i in rr];L2=[2*i+2 for i in rr]
 G.add(G.count(L2,1))
 G.add(G.count(L2,2),G.count(L1,5)) # one demand-2 leaves four colors
 G.add(G.count(L2,3),G.count(L1,3)) # two demand-2 leave at least one
 if a:
  Q=[2*ix[tuple(sorted((a-1,b)))]+2 for b in range(k) if b!=a-1]
  for j in range(1,k):G.add(-G.count(Q,j),G.count(L2,j)) # sort by number of demand-2 edges
# Articulation or separate pieces cannot be minimal: suffix alphabet
# permutations align one shared vertex, then combine colorings.
for v in range(k):
 R=[a for a in range(k) if a!=v]
 for n in range(1,1<<(len(R)-1)):
  A=[R[i] for i in range(len(R)) if n>>i&1];B=[a for a in R if a not in A]
  G.add(*[2*ix[tuple(sorted((a,b)))]+1 for a in A for b in B])
# A two-vertex component of demand-2 graph can always be colored:
# each vertex forbids at most k-2 <=5 outside cells, leaving >=4.
# Two >=4-cell lists always admit a pair differing in both coordinates:
# any >=4 cells contain two differing in both, whose common rook
# neighborhoods contain only two cells, contradiction to other list >=4.
if k<=7:
 for a,b in E:
  G.add(*[2*ix[tuple(sorted((v,w)))]+2 for v in (a,b) for w in range(k) if w not in (a,b)])
clauses.update(G.C)
# Resume the previously verified realizable minimal patterns.
prior=Path(f'/tmp/a373-realizable{k}-incremental-reps.json')
old=json.load(open(prior)) if prior.exists() else []
for q in old:clauses.update(block(r) for r in orbit(q))
f=Path(f'/tmp/a373-realizable{k}-maximal-master.cnf');f.write_text(f'p cnf {G.n} {len(clauses)}\n'+'\n'.join(' '.join(map(str,q))+' 0' for q in sorted(clauses))+'\n')
dummy=Path('/tmp/a373-abstract-dummy.cnf');dummy.write_text('p cnf 1 1\n1 0\n');sl=Path(f'/tmp/a373-abstract{k}.slots');sl.write_text(' '.join(map(str,range(1,2*m+1)))+'\n')
p=subprocess.Popen(['/tmp/a373-incremental-phase',str(f),str(dummy),str(sl)],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1);assert p.stdout.readline().strip()=='READY'
reps=[tuple(q) for q in old];total=0;t0=time.monotonic()
for it in range(iterations):
 t=time.monotonic();p.stdin.write(f'M {lim}\n');p.stdin.flush();rc,*q=map(int,p.stdout.readline().split());st=time.monotonic()-t
 if rc!=10:print('status',rc,'types',len(reps),'sec',st,'total',time.monotonic()-t0,flush=True);break
 q=set(q);d=[2 if 2*i+2 in q else int(2*i+1 in q) for i in range(m)];assert not possible(d)
 for i in range(m):
  while d[i]:
   d[i]-=1
   if possible(d):d[i]+=1;break
 assert not possible(d)
 for i in range(m):
  if d[i]:
   a=d[:];a[i]-=1;assert possible(a)
 O=orbit(d);rep=min(O);assert rep not in reps;reps.append(rep)
 no={block(r) for r in O}-clauses;clauses.update(no);total+=len(no)
 p.stdin.write(f'ADD {len(no)}\n'+'\n'.join(' '.join(map(str,q))+' 0' for q in sorted(no))+'\n');p.stdin.flush();assert p.stdout.readline().strip()=='OK'
 print(it,'demands',sum(d),'orbit',len(no),'total',total,'solve',round(st,5),'time',round(time.monotonic()-t,4),flush=True)
 json.dump(reps,open(f'/tmp/a373-realizable{k}-maximal-reps.json','w'))
p.stdin.write('Q\n');p.stdin.flush();p.wait()
print('finished',len(reps),'time',time.monotonic()-t0,flush=True)
