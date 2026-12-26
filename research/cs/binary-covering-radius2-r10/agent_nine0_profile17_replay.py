#!/usr/bin/env python3
"""Stdlib exact replay of the (17, 4^7, 5) spectral pruning.
No LP solver required. Remaining nine geometry cases are excluded in proof note."""
from pathlib import Path
import itertools,collections,json,functools
root=Path(__file__).parent
p=(17,)+(4,)*7+(5,)
def fw(A,c):return sum(1-2*((c&a).bit_count()&1) for a in A)
def xor(A):return functools.reduce(int.__xor__,A,0)
def genrows():
 pairs=[[(x,x^d) for x in range(8) if x<(x^d)] for d in range(1,8)]
 V=set()
 for R in itertools.product(range(-4,5,2),repeat=7):
  for f in (1,3,5):
   A=R+(f,)
   if any(abs(sum(A[x]*A[y] for x,y in m))>4 for m in pairs):continue
   for b in range(1,18,2):
    if b*f>21 or any(b*abs(x)>4 for x in R):continue
    V.add((b*b,)+tuple(t*t for t in A))
 return sorted(V)
V=genrows();assert len(V)==177
assert set(V)=={tuple(map(int,x.split())) for x in (root/'profilecases/9-0.txt.walsh.2').read_text().splitlines()}
def hist(A,dim,n):
 h=collections.Counter(abs(fw(A,c)) for c in range(1,1<<dim))
 return tuple(h[a] for a in range(n%2,n+1,2))
def normalsets(n,dim,ranks=None):
 for k in (ranks if ranks is not None else range(1,min(dim,n-1)+1)):
  B={0}|{1<<i for i in range(k)}
  if n>1<<k:continue
  for E in itertools.combinations(set(range(1<<k))-B,n-len(B)):yield B|set(E)
H4=sorted({hist(A,6,4) for A in normalsets(4,6)})
H5=sorted({hist(A,6,5) for A in normalsets(5,6)})
assert H4==[(24,32,7),(48,0,15)] and H5==[(40,20,3),(48,8,7)]
H8=collections.defaultdict(list)
for A in normalsets(8,5,[4,5]):H8[hist(A,5,8)].append(A)
for A in H8[(22,0,8,0,1)]:
 assert sum({x^u for x in A}==A for u in range(32))==2
for A in H8[(19,0,12,0,0)]:
 def good(X):
  X=set(X);Y=A-X;U={x^min(X) for x in X};W={x^min(Y) for x in Y}
  return len(U&W)==1 and xor(X)==xor(Y)==0 and (min(X)^min(Y)) not in {u^v for u in U for v in W}
 assert any(good(X) for X in itertools.combinations(A,4))
assert len(H8[(22,0,8,0,1)])==len(H8[(19,0,12,0,0)])==10
# The complete stabilizer of the special H label 7 under affine H permutations.
G=[]
for b in itertools.product(range(1,8),repeat=3):
 M=[xor(b[i] for i in range(3) if x>>i&1) for x in range(8)]
 if len(set(M))==8:G.append((0,)+tuple(1+(M[x^7]^7) for x in range(8)))
assert len(G)==168
T=[h for h in itertools.product([()],*([H4]*7),H5) if all(tuple(h[i] for i in g)>=h for g in G)]
assert len(T)==20
def key(label,base=False):
 t=tuple(tuple(x) for x in label['types'])
 if base:return t
 return (t,tuple(label['code']),None if label['quotientB0hist'] is None else tuple(label['quotientB0hist']))
data=json.load(open(root/'agent-nine0-profile17-cert.json'))
base={key(q,True):q for q in data['base_duals']}
ref={key(q):q for q in data['refined_duals']}
surv={key(q):q for q in data['survivors']}
used_base=set();used_ref=set();used_surv=set()
def verify(rows,rhs,neq,cert):
 if cert.get('empty'):assert not rows;return
 y=cert['dual'];assert len(y)==len(rhs)
 assert all(a>=0 for a in y[neq:])
 assert sum(a*b for a,b in zip(y,rhs))==cert['contradiction']<0
 assert all(sum(a*b for a,b in zip(y,row))>=0 for row in rows)
def matrix(h,V,code=None,bh=None):
 rows=[];rhs=[63]+[64*n-n*n for n in p]
 for i,hh in enumerate(h):
  if hh:rhs+=list(hh)
 if code is not None:
  rhs+=[64//len(code)-(a==0) for a in code]
 rank=0 if code is None else len(code).bit_length()-1
 if bh is not None:
  rhs += [n+(64-(64>>rank) if i==0 else 0) for i,n in enumerate(bh)]
 neq=len(rhs);rhs += [17**4-64*(3*17**2-2*17),1]
 for v in V:
  r=[1]+list(v);allowed=True
  for i,hh in enumerate(h):
   if hh:
    vals=[a*a for a in range(p[i]%2,p[i]+1,2)]
    r += [int(v[i]==a) for a in vals]
    if code is not None and not any(v[i]==a and n for a,n in zip(vals,hh)):allowed=False
  if code is not None:
   if any(v[i]==4 and p[i]==4 and h[i]!=(24,32,7) for i in range(9)):allowed=False
   pat=sum(1<<i for i in range(9) if p[i]==4 and h[i]==(24,32,7) and v[i]==4)
   if pat not in code:allowed=False
   r += [int(pat==a) for a in code]
  if bh is not None:
   for a,count in enumerate(bh):
    mag=2*a*(1<<rank);r.append(int(v[0] in ((mag-1)**2,(mag+1)**2)))
  r += [-v[0]**2,int(v[0]==289)]
  if allowed:rows.append(r)
 return rows,rhs,neq
def codes(h):
 tet=[i for i,x in enumerate(h) if p[i]==4 and x==(24,32,7)]
 if not tet:return [(0,)]
 K=sum(1<<i for i in tet);C={(0,K)}
 for q in itertools.product((1,2,3),repeat=len(tet)):
  if len(set(q))<2:continue
  a=sum(1<<i for i,z in zip(tet,q) if z&1);b=sum(1<<i for i,z in zip(tet,q) if z&2);C.add(tuple(sorted((0,a,b,a^b))))
 aut=[g for g in G if tuple(h[i] for i in g)==h]
 return [c for c in sorted(C) if all(c<=tuple(sorted(sum(1<<i for i,j in enumerate(g) if a>>j&1) for a in c)) for g in aut)]
for h in T:
 if h in base:
  verify(*matrix(h,V),base[h]);used_base.add(h);continue
 for c in codes(h):
  Bhs=[None] if len(c)==1 else (list(H8) if len(c)==2 else [(6,8,1)])
  for bh in Bhs:
   k=(h,c,bh)
   if k in ref:
    verify(*matrix(h,V,c,bh),ref[k]);used_ref.add(k)
   elif k in surv:used_surv.add(k)
   else:raise AssertionError(('missing branch',k))
assert used_base==set(base) and used_ref==set(ref) and used_surv==set(surv)
assert (len(used_base),len(used_ref),len(used_surv))==(6,115,9)
cc=collections.Counter()
for h,c,bh in used_surv:
 nt=sum(z==(24,32,7) for z in h)
 if not nt:assert c==(0,) and bh is None;cc['all planes']+=1
 else:
  assert len(c)==2 and nt in (3,4)
  assert bh in [(22,0,8,0,1),(19,0,12,0,0)]
  cc[str(bh)]+=1
assert cc=={'all planes':2,'(22, 0, 8, 0, 1)':6,'(19, 0, 12, 0, 0)':1}
print('VERIFIED 177 character rows; 20 type branches; 6 base + 115 refined exact integer duals; nine remaining geometry cases',dict(cc))
