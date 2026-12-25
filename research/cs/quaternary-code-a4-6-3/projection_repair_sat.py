"""General two-column projection repair. Keep all but K incumbent
projections, choose >=M+1 projected words, recolor omitted columns jointly.
Enumerate compatible disjoint four-clique anchors; if <=K deletions,
at least one of K+1 disjoint anchors survives, so all branches cover."""
import itertools,sys,time
from pathlib import Path
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
C=Path(sys.argv[1]).read_text().split();M=len(C);n=len(C[0]);d=int(sys.argv[2]);cols=tuple(map(int,sys.argv[3].split(',')));K=int(sys.argv[4]);budget=int(sys.argv[5]);assert len(cols)==2
keep=[i for i in range(n)if i not in cols];P=[''.join(w[i]for i in keep)for w in C];assert len(set(P))==M
allp=[''.join(w)for w in itertools.product('0123',repeat=len(keep))]
new=[w for w in allp if w not in set(P) and sum(D(w,v)<d-2 for v in P)<=K]
V=P+new;N=len(V)
print('removed columns',cols,'incumbent',M,'new candidate projections',len(new),'K',K,flush=True)
def act(i):return 25*i+1
def x(i,j,a):return 25*i+2+4*j+a
def y(i,a,b):return 25*i+10+4*a+b
def palette(i):
 for j in range(2):
  L=[x(i,j,a)for a in range(4)];yield [-act(i)]+L
  for a in L:yield [-a,act(i)]
  for a,b in itertools.combinations(L,2):yield [-a,-b]
 for a in range(4):
  for b in range(4):
   v=y(i,a,b);yield [-v,x(i,0,a)];yield [-v,x(i,1,b)];yield [v,-x(i,0,a),-x(i,1,b)]
def edge(i,j,r):
 if r<d-2:yield [-act(i),-act(j)]
 if r==d-2:
  for k in range(2):
   for a in range(4):yield [-x(i,k,a),-x(j,k,a)]
 if r==d-1:
  for a in range(4):
   for b in range(4):yield [-y(i,a,b),-y(j,a,b)]
Clauses=[z for i in range(N)for z in palette(i)]
for i in range(N):
 for j in range(i):Clauses.extend(edge(i,j,D(V[i],V[j])))
# Need M+1 overall and at most K omitted incumbent projections.
c1=CardEnc.atleast([act(i)for i in range(N)],bound=M+1,top_id=25*N,encoding=EncType.totalizer)
c2=CardEnc.atmost([-act(i)for i in range(M)],bound=K,top_id=c1.nv,encoding=EncType.seqcounter)
Clauses+=c1.clauses+c2.clauses
G=[{j for j,v in enumerate(P)if D(w,v)==d-2}for w in P]
anchors=[];used=set()
for a in range(M):
 if a in used:continue
 found=False
 for b in sorted(j for j in G[a]if j>a and j not in used):
  common=G[a]&G[b]-used
  for c in sorted(j for j in common if j>b):
   for e in sorted(j for j in common&G[c]if j>c):
    anchors.append([a,b,c,e]);used|={a,b,c,e};found=True;break
   if found:break
  if found:break
 if len(anchors)>K:break
if len(anchors)<=K:anchors=[[]]
print('vars',max(c1.nv,c2.nv),'clauses',len(Clauses),'anchor branches',len(anchors),flush=True)
start=time.monotonic();unknown=0;no=0
with Solver(name='cadical195',bootstrap_with=Clauses)as s:
 for ix,v in enumerate(anchors):
  pm=[{int(C[i][cols[j]]):a for a,i in enumerate(v)}for j in range(2)]if v else [{a:a for a in range(4)}for j in range(2)]
  s.set_phases([act(i)for i in range(M)]+[-act(i)for i in range(M,N)]+[x(i,j,pm[j][int(w[cols[j]])])for i,w in enumerate(C)for j in range(2)])
  assume=[x(i,j,a)for a,i in enumerate(v)for j in range(2)]
  s.conf_budget(budget);result=s.solve_limited(assumptions=assume,expect_interrupt=True)
  print('anchor',ix,'SAT',result,'time',time.monotonic()-start,flush=True)
  if result:
   z=set(s.get_model());ans=[]
   for i,prefix in enumerate(V):
    if act(i)not in z:continue
    a=['']*n
    for j,p in enumerate(keep):a[p]=prefix[j]
    for j,p in enumerate(cols):a[p]=str(next(v for v in range(4)if x(i,j,v)in z))
    ans.append(''.join(a))
   assert len(ans)>=M+1 and len(ans)==len(set(ans)) and all(D(a,b)>=d for a,b in itertools.combinations(ans,2))
   Path(f'answer-{n}-{d}-projection-repair.txt').write_text('\n'.join(ans)+'\n');print('FOUND',len(ans),flush=True);sys.exit()
  if result is None:unknown+=1
  else:no+=1
print('DONE NO',no,'UNKNOWN',unknown,'time',time.monotonic()-start,flush=True)
