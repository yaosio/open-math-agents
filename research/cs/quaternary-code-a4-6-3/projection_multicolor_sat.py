"""General fixed-projection recoloring for omitted k<d columns.
Shared per-pair equality variables reduce a large tuple-clause encoding
to at most k equality bits and an at-most-(k-d+distance) condition.
Exact bounded SAT, never infer UNSAT from a cap.
"""
from pathlib import Path
from itertools import product,combinations
import sys,time,json
from pysat.solvers import Solver
D=lambda a,b:sum(x!=y for x,y in zip(a,b))
C=Path(sys.argv[1]).read_text().split();M=len(C);n=len(C[0]);d=int(sys.argv[2]);cols=tuple(map(int,sys.argv[3].split(',')));k=len(cols);budget=int(sys.argv[4]);assert k<d
keep=[i for i in range(n)if i not in cols];P=[''.join(w[i]for i in keep)for w in C];assert len(set(P))==M
cand=[''.join(w)for w in product('0123',repeat=len(keep))if ''.join(w)not in set(P) and all(D(''.join(w),v)>=d-k for v in P)]
orig=len(cand);gproj=[]
if len(sys.argv)>5:
 for z in json.loads(Path(sys.argv[5]).read_text()):
  if 'translation'in z:
   a=z['translation'];gproj.append({i:(i,[x^a[i]for x in range(4)])for i in keep})
  else:
   if {j for i,j,p in z['assign']if i in keep}!=set(keep):continue
   gproj.append({i:(j,[p[x^z['root'][i]]^z['target'][j]for x in range(4)])for i,j,p in z['assign']if i in keep})
 def action(w,g):
  v=['']*len(keep)
  for i,(j,p)in g.items():v[keep.index(j)]=str(p[int(w[keep.index(i)])])
  return ''.join(v)
 for g in gproj:assert {action(w,g)for w in P}==set(P)
 cand=[w for w in cand if w==min(action(w,g)for g in gproj)]
print('n,d',n,d,'omitted',cols,'projection candidates',orig,'->',len(cand),'stabilizers',len(gproj),flush=True)
def x(i,j,a):return 1+4*(i*k+j)+a
nv=4*k*(M+1);E=[]
for i in range(M+1):
 for j in range(k):
  L=[x(i,j,a)for a in range(4)];E.append(L);E.extend([-u,-v]for u,v in combinations(L,2))
def pair(i,j,r,guard=0):
 global nv
 result=[];s=k-d+r
 if s>=k:return result
 if s<0:return [[-guard]]if guard else [[]]
 if s==0:
  result=[[-x(i,t,a),-x(j,t,a)]for t in range(k)for a in range(4)]
 else:
  Q=[]
  for t in range(k):
   nv+=1;e=nv;Q.append(e)
   for a in range(4):result.extend([[-x(i,t,a),-x(j,t,a),e],[-e,-x(i,t,a),x(j,t,a)]])
  result.extend([-q for q in z]for z in combinations(Q,s+1))
 return [[-guard]+z for z in result]if guard else result
for i in range(M):
 for j in range(i):E.extend(pair(i,j,D(P[i],P[j])))
# Normalize a largest all-columns-different clique (distance d-k).
G=[{j for j,v in enumerate(P)if D(w,v)==d-k}for w in P];anchor=[0]
for i in range(M):
 if len(anchor)==4:break
 for j in G[i]:
  if j<=i:continue
  if len(anchor)<2:anchor=[i,j]
  for a in G[i]&G[j]:
   if a<=j:continue
   if len(anchor)<3:anchor=[i,j,a]
   for b in G[i]&G[j]&G[a]:
    if b>a:anchor=[i,j,a,b];break
   if len(anchor)==4:break
  if len(anchor)==4:break
for a,i in enumerate(anchor):
 for j in range(k):E.append([x(i,j,a)])
pm=[]
for j,c in enumerate(cols):
 z={int(C[i][c]):a for a,i in enumerate(anchor)}
 z.update(zip([a for a in range(4)if a not in z],[a for a in range(4)if a not in z.values()]))
 pm.append(z)
print('base vars',nv,'clauses',len(E),'anchor',anchor,flush=True)
cand.sort(key=lambda w:sum(D(w,v)==d-k for v in P));start=time.monotonic();no=0;unknown=[];acts=[]
with Solver(name='cadical195',bootstrap_with=E)as s:
 s.set_phases([x(i,j,pm[j][int(w[c])])for i,w in enumerate(C)for j,c in enumerate(cols)])
 for q,w in enumerate(cand):
  nv+=1;act=nv;acts.append(act)
  for i,v in enumerate(P):
   for z in pair(M,i,D(w,v),act):s.add_clause(z)
  s.conf_budget(budget)
  r=s.solve_limited(assumptions=[act]+[-a for a in acts[:-1]],expect_interrupt=True)
  if r:
   z=set(s.get_model());ans=[]
   for i,v in enumerate(P+[w]):
    a=['']*n
    for j,p in enumerate(keep):a[p]=v[j]
    for j,p in enumerate(cols):a[p]=str(next(v for v in range(4)if x(i,j,v)in z))
    ans.append(''.join(a))
   assert len(ans)==M+1 and all(D(a,b)>=d for a,b in combinations(ans,2))
   Path(f'answer-{n}-{d}-projection-multicolor.txt').write_text('\n'.join(ans)+'\n');print('FOUND',len(ans),time.monotonic()-start,flush=True);sys.exit()
  elif r is None:unknown.append(w)
  else:no+=1
  if(q+1)%5==0:print('progress',q+1,'NO',no,'UNKNOWN',len(unknown),'time',time.monotonic()-start,flush=True)
print('DONE NO',no,'UNKNOWN',len(unknown),'seconds',time.monotonic()-start,'unknown words',unknown,flush=True)
