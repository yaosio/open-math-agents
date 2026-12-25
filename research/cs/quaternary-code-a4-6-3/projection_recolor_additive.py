"""Two-column recoloring with explicit 16-label variables, line/face
constraints, full-line symmetry normalization, automorphism projection quotient."""
import itertools,sys,time,json
from pathlib import Path
from pysat.solvers import Solver
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
C=Path(sys.argv[1]).read_text().split();M=len(C);n=len(C[0]);d=int(sys.argv[2]);cols=tuple(map(int,sys.argv[3].split(',')));budget=int(sys.argv[4]);assert len(cols)==2 and d>=3
keep=[i for i in range(n)if i not in cols];P=[''.join(w[i]for i in keep)for w in C];assert len(set(P))==M
allp=[''.join(w)for w in itertools.product('0123',repeat=len(keep))]
candidates=[w for w in allp if w not in set(P) and all(D(w,v)>=d-2 for v in P)]
full=len(candidates)
if len(sys.argv)>5:
 G=[]
 for z in json.loads(Path(sys.argv[5]).read_text()):
  if 'translation'in z:
   a=z['translation'];G.append({i:(i,[x^a[i]for x in range(4)])for i in keep})
  else:
   if {j for i,j,p in z['assign']if i in keep}!=set(keep):continue
   G.append({i:(j,[p[x^z['root'][i]]^z['target'][j]for x in range(4)])for i,j,p in z['assign']if i in keep})
 def act(w,g):
  v=['']*len(keep)
  for i,(j,p)in g.items():v[keep.index(j)]=str(p[int(w[keep.index(i)])])
  return ''.join(v)
 for g in G:
  assert {act(w,g)for w in P}==set(P)
 candidates=[w for w in candidates if w==min(act(w,g)for g in G)]
 print('verified projection automorphisms',len(G),'candidates',full,'->',len(candidates),flush=True)

if len(P)*2==len(allp):
 def xor(a,b):return ''.join(str(int(x)^int(y))for x,y in zip(a,b))
 S=set(P);assert all(xor(a,b)in S for a in S for b in S)
 assert all(xor(candidates[0],w)in S for w in candidates)
 print('additive hyperplane coset quotient',len(candidates),'-> 1',flush=True)
 candidates=candidates[:1]
print('removed columns',cols,'existing',M,'candidates',len(candidates),flush=True)
def x(i,j,a):return 24*i+4*j+a+1
def y(i,a,b):return 24*i+8+4*a+b+1
def palette(i):
 for j in range(2):
  V=[x(i,j,a)for a in range(4)];yield V
  for a,b in itertools.combinations(V,2):yield [-a,-b]
 for a in range(4):
  for b in range(4):
   v=y(i,a,b);yield [-v,x(i,0,a)];yield [-v,x(i,1,b)];yield [v,-x(i,0,a),-x(i,1,b)]
def edge(i,j,r):
 if r==d-2:
  for k in range(2):
   for a in range(4):yield [-x(i,k,a),-x(j,k,a)]
 if r==d-1:
  for a in range(4):
   for b in range(4):yield [-y(i,a,b),-y(j,a,b)]
Clauses=[z for i in range(M+1)for z in palette(i)]
for i in range(M):
 for j in range(i):Clauses.extend(edge(i,j,D(P[i],P[j])))
# Any clique of four projection vertices at dist d-2 has each of four
# symbols in each omitted col exactly once. Fix all four labels via
# independent symbol permutations in the two columns.

anchor=None
# Enumerate all four-vertex distance-(d-2) cliques (up to a useful cap).
# Every such clique requires all four colors on BOTH omitted columns;
# redundant positive clauses improve unit propagation.
G=[{j for j,v in enumerate(P)if D(w,v)==d-2}for w in P]
count=0
for a in range(M):
 if count>=10000:break
 for b in sorted(j for j in G[a]if j>a):
  common=G[a]&G[b]
  for c in sorted(j for j in common if j>b):
   for e in sorted(j for j in common&G[c] if j>c):
    v=[a,b,c,e]
    for j in range(2):
     for color in range(4):Clauses.append([x(i,j,color)for i in v])
    if anchor is None or sum(len(G[i])for i in v)>sum(len(G[i])for i in anchor):anchor=v
    count+=1
    if count>=10000:break
   if count>=10000:break
  if count>=10000:break
print('four-cliques',count,flush=True)
if anchor:
 pm=[{int(C[i][cols[j]]):a for a,i in enumerate(anchor)}for j in range(2)]
 for a,i in enumerate(anchor):
  for j in range(2):Clauses.append([x(i,j,a)])
else:
 pm=[{a:a^int(C[0][cols[j]]) for a in range(4)}for j in range(2)]
 for j in range(2):Clauses.append([x(0,j,0)])
print('base vars',24*(M+1),'clauses',len(Clauses),'full line anchor',anchor,flush=True)
candidates.sort(key=lambda w:sum(D(w,v)==d-2 for v in P))
start=time.monotonic();no=0;unknown=[];acts=[]
with Solver(name='cadical195',bootstrap_with=Clauses)as s:
 s.set_phases([x(i,j,pm[j][int(w[cols[j]])])for i,w in enumerate(C)for j in range(2)])

 for q,w in enumerate(candidates):
  act=24*(M+1)+q+1;acts.append(act)
  for i,v in enumerate(P):
   for e in edge(M,i,D(w,v)):s.add_clause([-act]+e)
 pending=list(range(len(candidates)))
 for bd in [budget,10*budget,100*budget]:
  new=[]
  for q in pending:
   w=candidates[q];act=acts[q]
   s.conf_budget(bd);result=s.solve_limited(assumptions=[act]+[-a for a in acts if a!=act],expect_interrupt=True)
   if result:
    z=set(s.get_model());ans=[]
    for i,v in enumerate(P+[w]):
     a=['']*n
     for j,p in enumerate(keep):a[p]=v[j]
     for j,p in enumerate(cols):a[p]=str(next(v for v in range(4)if x(i,j,v)in z))
     ans.append(''.join(a))
    assert len(ans)==M+1 and all(D(a,b)>=d for a,b in itertools.combinations(ans,2))
    Path(f'answer-{n}-{d}-projection-recolor-labels.txt').write_text('\n'.join(ans)+'\n');print('FOUND',len(ans),time.monotonic()-start,flush=True);sys.exit()
   elif result is None:new.append(q)
   else:no+=1
  pending=new
  print('pass budget',bd,'NO',no,'UNKNOWN',len(pending),'time',time.monotonic()-start,flush=True)
  if not pending:break
 unknown=[candidates[q]for q in pending]
print('DONE','NO',no,'UNKNOWN',len(unknown),'time',time.monotonic()-start,'unresolved',unknown,flush=True)
