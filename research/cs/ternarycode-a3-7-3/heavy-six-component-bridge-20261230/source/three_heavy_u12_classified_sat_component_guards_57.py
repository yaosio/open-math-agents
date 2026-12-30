"""Exact normalized H3 U12 branch. Heptad fixed by its full tail-isometry orbit."""
from cnf_counter import CNF
from itertools import product,combinations,permutations
from pathlib import Path
import sys
P=list(product(range(3),repeat=3));V=list(product(range(3),repeat=4));hd=lambda a,b:sum(x!=y for x,y in zip(a,b))
H={0,4,8};U={i for i,p in enumerate(P) if all(hd(p,P[h])>=2 for h in H)};O=set(range(27))-U-H;assert len(U)==len(O)==12
# One perfect ternary 4D [4,2,3] code, delete two distinct words.
S=[V[i] for i in [4,11,24,35,39,46,54]]
assert len(S)==7 and all(hd(a,b)>=3 for a,b in combinations(S,2))
orb=set()
for p in permutations(range(4)):
 for t in product(range(3),repeat=4):
  for z in product((1,2),repeat=4):
   orb.add(tuple(sorted(tuple((z[j]*v[p[j]]+t[j])%3 for j in range(4)) for v in S)))
assert len(orb)==2592 # complete known/verified heptad catalog
# Independently enumerate all heptads to justify normalization.
A=[sum(1<<j for j,w in enumerate(V) if hd(v,w)>=3) for v in V]
def en(m,k,s):
 if not k:yield s;return
 while m.bit_count()>=k:
  b=m&-m;m^=b;j=b.bit_length()-1
  yield from en(m&A[j],k-1,s|b)
L={tuple(V[j] for j in range(81) if m>>j&1) for m in en((1<<81)-1,7,0)}
assert L==orb
C=CNF(0)
target=int(sys.argv[1]);assert target in (56,57,58)
cases=[];maxcover=[]
for l in Path('../scratch-cache/heavy-triple-covered-capacity-s3-survivors.txt').read_text().splitlines():
 head,*tail=l.split(':');assert len(tail)==3
 if int(head.split()[2])<79-target:continue
 hs=[{V[int(x)] for x in q.split()} for q in tail]
 assert hs[0]==set(S) and all(len(q)==7 for q in hs)
 cases.append(dict(zip(sorted(H),hs)));maxcover.append(int(head.split()[2]))
assert len(cases)=={56:3,57:59,58:739}[target]
def allowed(p,v,hs):
 return (v in hs[p]) if p in H else all(hd(P[p],P[h])+hd(v,w)>=3 for h in H for w in hs[h])
W=[(p,v) for p in range(27) for v in V if any(allowed(p,v,hs) for hs in cases)]
X={P[p]+v:C.var() for p,v in W};slots={}
for p in range(27):slots[p]=[X[P[p]+v] for v in V if P[p]+v in X]
for x in slots[0]:C.add(x)
Z=[C.var() for _ in cases];C.exact(Z,1)
for z,hs in zip(Z,cases):
 # Selecting case forces its 21 heavy words. Existing H exact-seven
 # and pair-distance incompatibilities imply EVERY exclusion constraint.
 # No need to duplicate each forbidden non-heavy word per selector.
 for p in H:
  for v in hs[p]:C.add(-z,X[P[p]+v])
u={}
for p in range(27):
 cap=7 if p in H else 6 if p in U else 2
 u[p]=[C.count(slots[p],k) for k in range(1,cap+1)];C.atmost(slots[p],cap)
 if p in H:C.add(u[p][6])
# Exact H count is 21 already; use the small existing unary fiber
# occupancies, not a second count over hundreds of raw word variables.
C.exact_groups([[-x for x in reversed(u[p])] for p in sorted(U)],72-target)
C.exact_groups([[-x for x in reversed(u[p])] for p in sorted(O)],target-55)
for a in (1,2):C.add(C.count([-v for p in U if P[p][0]==a for v in u[p]],3))
if target==56:
 for p in O:
  if P[p][0]!=0:C.add(u[p][1]) # all six diagonal covered fibers size 2

for a,b in combinations(X,2):
 if hd(a,b)<3:C.add(-X[a],-X[b])
# Residual prefix Klein four: exchange x0=1,2 and/or transpose
# the two remaining prefix coordinates. These preserve every heavy case
# individually and preserve all word/tail distances. Select lex maximum
# of unary occupancies followed by word indicators; first 180 moving
# word bits only, enough without a long extra comparator chain.
def lex_ge(a,b):
 assert len(a)==len(b);e=C.true
 for x,y in zip(a,b):
  if x==y:continue
  C.add(-e,x,-y)
  z=C.var()
  C.add(-z,e);C.add(-z,-x,y);C.add(-z,x,-y)
  C.add(-e,-x,-y,z);C.add(-e,x,y,z)
  e=z
for flip,swap in [(1,0),(0,1),(1,1)]:
 def g(p):return ((3-p[0] if p[0] else 0) if flip else p[0],p[2] if swap else p[1],p[1] if swap else p[2])
 a=[];b=[]
 for p in sorted(U|O):
  j=P.index(g(P[p]));assert len(u[p])==len(u[j]);a.extend(u[p]);b.extend(u[j])
 Wpairs=[]
 for w,x in sorted(X.items()):
  w2=g(w[:3])+w[3:];assert w2 in X
  if w!=w2:Wpairs.append((x,X[w2]))
 for x,y in Wpairs[:180]:a.append(x);b.append(y)
 lex_ge(a,b)
# Exact heavy-triple coverage classification supplies a per-case
# maximum offdiagonal mass maxcover-12. At O mass 79-target,
# diagonal six cells can therefore lose at most maxcover-(79-target)
# of their 12 available positions. Output pure existing-variable
# clauses separately so learned same-model implications stay reusable.
diagonal=[p for p in sorted(O) if P[p][0]!=0];assert len(diagonal)==6
diagclauses=[]
for z,m in zip(Z,maxcover):
 slack=m-(79-target);assert 0<=slack<=2
 if not slack:
  for p in diagonal:diagclauses.append((-z,u[p][1]))
 else:
  for Q in combinations([x for p in diagonal for x in u[p]],slack+1):
   diagclauses.append((-z,*Q))
Path(f'/tmp/a373-h3-u12-heavycases{target}-diag-clauses.cnf').write_text(''.join(' '.join(map(str,C))+' 0\n' for C in diagclauses))
print('case-specific diagonal clauses',len(diagclauses))
minimalclauses=[]
for l in Path(f"../scratch-cache/heavy-case-covered-minimal{target}.log").read_text().splitlines():
 if not l.startswith("witness "):continue
 _,case,*vals=l.split();case=int(case);vals=list(map(int,vals));assert len(vals)==12 and 0<=case<len(Z)
 # Each witness requires at least the specified occupancy in each
 # covered cell; no completion even omitting all other covered words.
 # Hence upward closure gives a guarded negative threshold clause.
 minimalclauses.append((-Z[case],*[-u[p][v-1] for p,v in zip(sorted(O),vals) if v]))
assert len(minimalclauses)=={57:354,58:5209}[target]
Path(f"/tmp/a373-h3-u12-heavycases{target}-covered-minimal-clauses.cnf").write_text("".join(" ".join(map(str,c))+" 0\n" for c in minimalclauses))
print("case-guarded minimal covered clauses",len(minimalclauses))

# Conditional heavy tuple / connected full-six component / covered
# lower-threshold obstruction from exact tail-isometry placement replay.
guards=[]
for l in Path(f"../scratch-cache/heavy-six-component-cover-minimal{target}.log").read_text().splitlines():
 if not l.startswith("guard "):continue
 _,c,m,q=l.split();c,m,q=map(int,(c,m,q));assert 0<=c<len(Z)
 a=[-Z[c]]
 for i,p in enumerate(sorted(U)):
  if m>>i&1:a.append(-u[p][5])
 for i,p in enumerate(sorted(O)):
  t=(q>>(2*i))&3;assert t in (0,1,3)
  if t:a.append(-u[p][1 if t==3 else 0])
 guards.append(tuple(a))
assert len(guards)=={56:128,57:2368,58:32238}[target]
Path(f"/tmp/a373-h3-u12-heavycases{target}-six-component-guards.cnf").write_text("".join(" ".join(map(str,c))+" 0\n" for c in guards))
print("heavy-specific component guards",len(guards))
# Compact fixed-projection star/ring constraints. Every literal means
# actual occupancy >= its index+1, not a raw word variable.
for p in range(27):
 N=[j for j in range(27) if hd(P[p],P[j])==1]
 s6=[u[j][5] for j in N if len(u[j])>=6];s5=[u[j][4] for j in N if len(u[j])>=5]
 for k in (4,5,6):
  if len(u[p])>=k:C.add(-u[p][k-1],-C.count(s6,9-k))
 if len(u[p])>=6:
  C.add(-u[p][5],-C.count(s5,4));C.add(-u[p][5],-C.count(s6,2),-C.count(s5,4))
 if len(u[p])>=5:
  C.add(-u[p][4],-C.count(s6,1),-C.count(s5,6))
  C.add(-u[p][4],-C.count(s6,3),-C.count(s5,4))
for l in Path('../scratch-cache/six-prefix-components.log').read_text().splitlines():
 if l.startswith('bad '):
  r=list(map(int,l.split()[1:]))
  if all(len(u[j])>=6 for j in r):C.add(*[-u[j][5] for j in r])
for l in Path('../scratch-cache/five-prefix-path-verify.log').read_text().splitlines():
 if l.startswith('bad '):
  p,*r=map(int,l.split()[1:])
  if len(u[p])>=5 and all(len(u[j])>=6 for j in r):C.add(-u[p][4],*[-u[j][5] for j in r])
for l in Path('../scratch-cache/six-prefix-ring-templates.log').read_text().splitlines():
 if l.startswith('bad '):
  a,b,*r=map(int,l.split()[1:])
  if len(u[a])>=4 and len(u[b])>=4 and all(len(u[j])>=6 for j in r):C.add(-u[a][3],-u[b][3],*[-u[j][5] for j in r])
# All exact full-six component capacities and short pair thresholds applicable
# in the selected projection; full H3 already fixed.
for l in Path('../scratch-cache/six-component-capacity-templates.log').read_text().splitlines():
 if not l.startswith('cap '):continue
 p,b,*r=map(int,l.split()[1:])
 if b<len(u[p]) and all(len(u[j])>=6 for j in r):C.add(-u[p][b],*[-u[j][5] for j in r])
for l in Path('../scratch-cache/six-component-pair-templates.log').read_text().splitlines():
 if not l.startswith('paircap '):continue
 p,q,a,b,*r=map(int,l.split()[1:])
 if len(r)<=4 and a<=len(u[p]) and b<=len(u[q]) and all(len(u[j])>=6 for j in r):C.add(-u[p][a-1],-u[q][b-1],*[-u[j][5] for j in r])
f=Path(f'/tmp/a373-h3-u12-heavycases{target}-s3-componentcheck.cnf');C.dump(f)
Path(f'/tmp/a373-h3-u12-heavycases{target}-s3-componentcheck.words').write_text(''.join(f'{x} {"".join(map(str,w))}\n' for w,x in X.items()))
print('heavy cases',len(cases),'heptads',len(L),'admissible words',len(X),'variables',C.n,'clauses',len(C.C))
