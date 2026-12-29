"""Independent replay of 791 normalized three-outlier profiles. Compatibility catalogs built by inverted incidence bitsets, not scanning all pair combinations. Final candidate pools checked by literal distances."""
from itertools import product,permutations,combinations
from collections import Counter
import time
W=list(product(range(3),repeat=5));ix={w:i for i,w in enumerate(W)};d=lambda a,b:sum(x!=y for x,y in zip(a,b));N=len(W);T={s:[w for w in W if sum(w)%3==s] for s in range(3)}
base=[tuple(map(int,x)) for x in ('00000','01221','12210','22101','21012','10122','02112','21120','11202','12021','20211')];assert len(base)==11 and all(sum(x)%3==0 for x in base) and min(d(a,b) for a,b in combinations(base,2))==3
# Use all coordinate permutations and independent translations, not the six pre-normalized images.
X11={s:set() for s in range(3)}
for p in permutations(range(5)):
 E=[tuple(w[i] for i in p) for w in base]
 for t in W:
  X11[sum(t)%3].add(tuple(sorted(ix[tuple((a+b)%3 for a,b in zip(w,t))] for w in E)))
X10={s:set() for s in range(3)}
for l in open('/tmp/a373-zero5-10.txt'):
 S=[tuple(map(int,x)) for x in l.split()]
 for s in range(3):X10[s].add(tuple(sorted(ix[((w[0]+s)%3,)+w[1:]] for w in S)))
assert all(len(X11[s])==486 and len(X10[s])==24300 for s in range(3))
for k in (10,11):
 X=X10 if k==10 else X11
 for s in range(3):X[s]=sorted(X[s])
# Neighborhoods via coordinate replacement, independent of Hamming-distance matrix.
B=[]
for w in W:
 q={ix[w]}
 for i in range(5):
  for a in range(3):q.add(ix[w[:i]+(a,)+w[i+1:]])
 B.append(q)
# Each right-hand code can be located by any word it contains; build bitset indexes.
PC={};F={}
for s in range(3):
 for k,X in ((10,X10),(11,X11)):
  D=[0]*N
  for j,S in enumerate(X[s]):
   for x in S:D[x]|=1<<j
  F[s,k]=D
for a,b in permutations(range(3),2):
 for k,X in ((10,X10),(11,X11)):
  right=X[b];all0=(1<<len(right))-1;L=[]
  for A in X11[a]:
   H=set().union(*(B[x] for x in A));bad=0
   for x in H:bad|=F[b,k][x]
   good=all0&~bad
   while good:
    z=good&-good;good-=z;j=z.bit_length()-1;S=right[j];assert not H.intersection(S)
    L.append((sum(1<<i for i in A),sum(1<<i for i in S),sum(1<<i for i in H|set().union(*(B[x] for x in S)))))
  assert len(L)==(486 if k==11 else 12636);PC[a,b,k]=L
# Build all normalized profiles by sorted coordinate-column pairs, independent of nested-loop stabilizer filtering.
W6=list(product(range(3),repeat=6));zero=(0,)*6;O=[z for z in W6 if sum(z)%3!=1 and d(z,zero)>=3]
profiles=set()
for z in O:
 for w in O:
  if d(z,w)>=3:profiles.add(tuple(sorted(zip(z,w))))
assert len(profiles)==791
L={}
for line in open('/tmp/a373-affine-three-outliers.log'):
 a=line.split()
 if len(a)>3 and len(a[0])==6 and len(a[1])==6 and a[0].isdigit() and a[1].isdigit():L[tuple(zip(map(int,a[0]),map(int,a[1])))]=int(a[2])
assert set(L)==profiles
n11=n10=0;maxnine=maxten=0;checked=0
for pr,i in L.items():
 z,w=tuple(x[0] for x in pr),tuple(x[1] for x in pr);P=[]
 for a in range(3):
  P.append(sum(1<<j for j,u in enumerate(W) if (sum(u)+a)%3==1 and all(d(u[:i]+(a,)+u[i:],v)>=3 for v in (zero,z,w))))
 for a,b in combinations(range(3),2):
  c=3-a-b
  for X,Y,H in PC[(1-a)%3,(1-b)%3,11]:
   if X&~P[a] or Y&~P[b]:continue
   n11+=1;R=P[c]&~H;maxnine=max(maxnine,R.bit_count());assert R.bit_count()<9
 for a,b in permutations(range(3),2):
  c=3-a-b
  if b>c:continue
  for X,Y,H in PC[(1-a)%3,(1-b)%3,10]:
   if X&~P[a] or Y&~P[b]:continue
   n10+=1;R=P[c]&~H;maxten=max(maxten,R.bit_count());assert R.bit_count()<=10
   if R.bit_count()==10:
    T0=[W[j] for j in range(N) if R>>j&1];assert min(d(x,y) for x,y in combinations(T0,2))<3;checked+=1
print('VERIFIED all',len(profiles),'profiles, compatible 11+11',n11,'11+10',n10,'largest third pools',maxnine,maxten,'literal distance checks on full10 pools',checked,flush=True)
