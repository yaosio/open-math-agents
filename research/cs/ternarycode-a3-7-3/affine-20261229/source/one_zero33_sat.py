"""Direct restricted 100-code construction: fix one optimal zero-sum 33-code, then two-color a set of 67 compatible six-trit tails."""
from itertools import product,permutations,combinations
from cnf_counter import CNF
import sys
W=list(product(range(3),repeat=6));d=lambda a,b:sum(x!=y for x,y in zip(a,b));H=[w for w in W if sum(w)%3==0];A={tuple(map(int,x)) for x in open('/tmp/a373-twozero33.txt').read().splitlines()[0].split()};S=[w for w in W if min(d(w,x) for x in A)>=2];idx={w:i for i,w in enumerate(S)};n=len(S);C=CNF(2*n);sel=[C.var() for _ in S];k=int(sys.argv[1]); l=67-k;assert 34<=k<=38
for i,s in enumerate(sel):
 a=2*i+1;b=a+1;C.add(-a,s);C.add(-b,s);C.add(-s,a,b);C.add(-a,-b)
for i,j in combinations(range(n),2):
 D=d(S[i],S[j]);
 if D<2:C.add(-sel[i],-sel[j])
 elif D==2:C.add(-2*i-1,-2*j-1);C.add(-2*i-2,-2*j-2)
# Build each color's exact total from three parity group thresholds; use proved near-affine caps.
for color,target in ((0,k),(1,l)):
 groups=[]
 for s in range(3):
  xs=[2*i+1+color for i,w in enumerate(S) if sum(w)%3==s];cap=29 if target>=34 else 33
  if s==0:cap=min(cap,32) # otherwise two fixed optimal33 sections cannot extend, previous two_zero33 proof
  C.atmost(xs,cap);groups.append([C.count(xs,j) for j in range(1,min(cap,len(xs))+1)])
 C.exact_groups(groups,target)
# 100-word code cannot have >94 in any affine hyperplane, so remaining sum0 tails total<=61.
C.atmost([sel[i] for i,w in enumerate(S) if sum(w)%3==0],61)
# Published A3(5,3)<=18 shortening bound for each coordinate/color; combine via group if useful.
for i in range(6):
 for a in range(3):
  for color in (0,1):
   xs=[2*j+1+color for j,w in enumerate(S) if w[i]==a];C.atmost(xs,18)
# Lex leader on projected tail selection vector under selected stabilizer generators, then same-size color relabel avoided by k>l.
# Stabilizer of A includes cyclic shift of coordinates1..5, reflection of those coordinates, and global constant translations.
gens=[]
for p in ([0,2,3,4,5,1],[0,5,4,3,2,1]):
 if {tuple(w[j] for j in p) for w in A}==A:gens.append([idx[tuple(w[j] for j in p)] for w in S])
for a in (1,):
 if {tuple((x+a)%3 for x in w) for w in A}==A:gens.append([idx[tuple((x+a)%3 for x in w)] for w in S])
for p in gens:
 e=C.true
 for i,j in enumerate(p):
  x,y=sel[i],sel[j]
  if x==y:continue
  C.add(-e,x,-y);z=C.var();C.add(-z,e);C.add(-z,-x,y);C.add(-z,x,-y);C.add(-e,-x,-y,z);C.add(-e,x,y,z);e=z
fn=f'/tmp/a373-one33-{k}.cnf';C.dump(fn);open(fn+'.words','w').write('\n'.join(''.join(map(str,w)) for w in S)+'\n');print('split',k,l,'candidates',n,'vars',C.n,'clauses',len(C.C),'parity counts',[sum(sum(w)%3==s for w in S) for s in range(3)],'gens',len(gens),flush=True)
