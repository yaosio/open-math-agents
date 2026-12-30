"""Exact normalized H3 U12 branch. Heptad fixed by its full tail-isometry orbit."""
from cnf_counter import CNF
from itertools import product,combinations,permutations
from pathlib import Path
import sys
P=list(product(range(3),repeat=3));V=list(product(range(3),repeat=4));hd=lambda a,b:sum(x!=y for x,y in zip(a,b))
H={0,4,8};U={i for i,p in enumerate(P) if all(hd(p,P[h])>=2 for h in H)};O=set(range(27))-U-H;assert len(U)==len(O)==12
# One perfect ternary 4D [4,2,3] code, delete two distinct words.
S=sorted(tuple((a,b,(a+b)%3,(a+2*b)%3)) for a,b in product(range(3),repeat=2))[2:]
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
W=[(p,v) for p in range(27) for v in V if (p==0 and v in S) or (p!=0 and all(hd(P[p],P[0])+hd(v,w)>=3 for w in S))]
X={P[p]+v:C.var() for p,v in W};slots={}
for p in range(27):slots[p]=[X[P[p]+v] for v in V if P[p]+v in X]
for x in slots[0]:C.add(x)
u={}
for p in range(27):
 cap=7 if p in H else 6 if p in U else 2
 u[p]=[C.count(slots[p],k) for k in range(1,cap+1)];C.atmost(slots[p],cap)
 if p in H:C.add(u[p][6])
C.exact_groups([u[p] for p in range(27)],100)
# Only residual U12 mass55..58, optionally target individual mass.
q=[x for p in U for x in slots[p]]
C.atmost(q,58)
if len(sys.argv)>1:
 m=int(sys.argv[1]);assert 55<=m<=58;C.exact(q,m)
for a,b in combinations(X,2):
 if hd(a,b)<3:C.add(-X[a],-X[b])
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
f=Path('/tmp/a373-h3-u12-rooted.cnf');C.dump(f)
Path('/tmp/a373-h3-u12-rooted.words').write_text(''.join(f'{x} {"".join(map(str,w))}\n' for w,x in X.items()))
print('heptads',len(L),'admissible words',len(X),'variables',C.n,'clauses',len(C.C))
