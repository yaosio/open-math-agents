# Exact simultaneous geometric triangulation compatibility checker.
# Requires python-sat. Integer orientation predicates, no floating geometry.
import itertools,random,time,json,sys
from pysat.solvers import Cadical195
from pysat.formula import IDPool
from pysat.card import CardEnc,EncType
def orient(a,b,c):
 return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
def gp(P):
 return len(set(P))==len(P) and all(orient(P[i],P[j],P[k]) for i,j,k in itertools.combinations(range(len(P)),3))
def hull(P):
 ids=sorted(range(len(P)),key=lambda i:P[i])
 def chain(A):
  L=[]
  for i in A:
   while len(L)>1 and orient(P[L[-2]],P[L[-1]],P[i])<=0:L.pop()
   L.append(i)
  return L
 return chain(ids)[:-1]+chain(ids[::-1])[:-1]
def cross(P,e,f):
 a,b=e;c,d=f
 if len(set(e+f))<4:return False
 return orient(P[a],P[b],P[c])*orient(P[a],P[b],P[d])<0 and orient(P[c],P[d],P[a])*orient(P[c],P[d],P[b])<0
def geom(P):
 n=len(P);assert gp(P)
 H=hull(P);order=H+[i for i in range(n) if i not in H]
 P=[P[i] for i in order];h=len(H);E=list(itertools.combinations(range(n),2))
 K=[0]*len(E)
 for i,e in enumerate(E):
  for j in range(i):
   if cross(P,e,E[j]):K[i]|=1<<j;K[j]|=1<<i
 forced=[i for i,k in enumerate(K) if not k]
 return P,h,E,K,forced
def empty_triangle(P,a,b,c):
 o=orient(P[a],P[b],P[c]);assert o
 for i,x in enumerate(P):
  if i in (a,b,c):continue
  if orient(P[a],P[b],x)*o>0 and orient(P[b],P[c],x)*o>0 and orient(P[c],P[a],x)*o>0:return False
 return True
def faces(P,E):
 E={tuple(sorted(e)) for e in E}
 return {tuple(t) for t in itertools.combinations(range(len(P)),3) if all(e in E for e in itertools.combinations(t,2)) and empty_triangle(P,*t)}
def independent_check(P,Q,h,ep,eq,phi):
 n=len(P);assert len(set(phi))==n and all(0<=v<n for v in phi)
 assert all((i<h)==(phi[i]<h) for i in range(n))
 assert len(ep)==len(eq)==3*n-h-3
 assert {tuple(sorted((phi[i],phi[j]))) for i,j in ep}==set(eq)
 for X,F in [(P,ep),(Q,eq)]:
  assert gp(X) and all(not cross(X,e,f) for e,f in itertools.combinations(F,2))
 assert {tuple(sorted(phi[i] for i in t)) for t in faces(P,ep)}==faces(Q,eq)
 return True
def sat_compat(P,Q,budget=200000,forced_only=False,sym=True,solver=Cadical195,forbid_fan=False,forbid_root=False,local_faces=False,fixed=None):
 P,h,E,K,F=geom(P);Q,h2,E2,L,G=geom(Q);n=len(P)
 assert len(Q)==n and h==h2 and n>=3
 I=IDPool();S=solver()
 def one(a):
  S.add_clause(a)
  for x,y in itertools.combinations(a,2):S.add_clause([-x,-y])
 M=[[I.id(('M',i,j)) if (i<h)==(j<h) else 0 for j in range(n)] for i in range(n)]
 for i in range(n):
  one([j for j in M[i] if j]);one([M[j][i] for j in range(n) if M[j][i]])
 if fixed:
  for i,j in fixed.items():
   assert M[i][j];S.add_clause([M[i][j]])
 if sym:
  R=[I.id(('rotation',k,s)) for k in range(h) for s in (-1,1)]
  one(R)
  for r,(k,s) in zip(R,itertools.product(range(h),(-1,1))):
   for i in range(h):S.add_clause([-r,M[i][(k+s*i)%h]])
 U=[I.id(('P',i)) for i in range(len(E))];V=[I.id(('Q',i)) for i in range(len(E))]
 for W,H,F0 in [(U,K,F),(V,L,G)]:
  for i in F0:S.add_clause([W[i]])
  for i,k in enumerate(H):
   for j in range(i):
    if k>>j&1:S.add_clause([-W[i],-W[j]])
  if not forced_only:
   C=CardEnc.equals(lits=W,bound=3*n-h-3,vpool=I,encoding=EncType.seqcounter)
   S.append_formula(C.clauses)
 if local_faces and not forced_only:
  # Local certificates replacing global cardinality-only propagation.
  # Every selected non-hull edge borders exactly one empty face on each side;
  # a hull edge borders one on its inward side. Face iff its three edges exist.
  EI={e:i for i,e in enumerate(E)}
  for X,W in [(P,U),(Q,V)]:
   sides=[[[],[]] for _ in E]
   for a,b,c in itertools.combinations(range(n),3):
    if not empty_triangle(X,a,b,c):continue
    f=I.id(('face',W[0],a,b,c))
    es0=[W[EI[e]] for e in ((a,b),(a,c),(b,c))]
    for e in es0:S.add_clause([-f,e])
    S.add_clause([f]+[-e for e in es0])
    for u,v,w in [(a,b,c),(a,c,b),(b,c,a)]:
     sides[EI[(u,v)]][int(orient(X[u],X[v],X[w])>0)].append(f)
   for i,(u,v) in enumerate(E):
    bd=u<h and v<h and ((v-u)%h in (1,h-1))
    for L in sides[i]:
     if bd and not L:continue
     S.add_clause([-W[i]]+L)
     for f,g in itertools.combinations(L,2):S.add_clause([-f,-g])
 if forbid_fan:
  assert h==3
  for W in [U,V]:
   for a in range(h):S.add_clause([-W[i] for i,e in enumerate(E) if a in e])
 if forbid_root:
  assert h==3
  for W in [U,V]:
   for a in range(h,n):S.add_clause([-W[E.index((i,a))] for i in range(h)])
 # Linking constraints for every possible assignment of both endpoints.
 for p,(i,j) in enumerate(E):
  for q,(x,y) in enumerate(E):
   for a,b in [(x,y),(y,x)]:
    if M[i][a] and M[j][b]:
     S.add_clause([-M[i][a],-M[j][b],-U[p],V[q]])
     S.add_clause([-M[i][a],-M[j][b],U[p],-V[q]])
 if budget:S.conf_budget(budget)
 t=time.perf_counter();ok=S.solve_limited() if budget else S.solve();dt=time.perf_counter()-t;stats=S.accum_stats();model=None
 if ok:
  X=set(v for v in S.get_model() if v>0)
  phi=[next(j for j in range(n) if M[i][j] in X) for i in range(n)]
  ep=[e for e,z in zip(E,U) if z in X];eq=[e for e,z in zip(E,V) if z in X]
  if not forced_only:independent_check(P,Q,h,ep,eq,phi)
  model={'P':P,'Q':Q,'h':h,'ep':ep,'eq':eq,'phi':phi}
 S.delete()
 return ok,dt,stats,model

if __name__=='__main__':
 # Helper's exact obstruction to stacked triangulations, with same
 # triangular hull and 3 interior points. Unrestricted SAT must succeed.
 H=[(0,0),(10,0),(0,10)]
 P=H+[(1,1),(8,1),(1,8)]
 Q=H+[(4,1),(5,4),(1,5)]
 print('stacked obstruction control',sat_compat(P,Q))
