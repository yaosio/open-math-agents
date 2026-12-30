"""Independent necessary owner→physical incidence reduction, five-five R5.
Complete known-q1/q2 type graph, ignore q>=3 sections. Use exact literal
signature columns including marked-cell row identity to coarsen to owner overlap.
"""
import sys,itertools,json
from collections import defaultdict,Counter
P=list(itertools.permutations(range(5)));pm=[[sum(1<<p[i] for i in range(5) if m>>i&1) for m in range(32)] for p in P]
E=defaultdict(set)
# Clean-clean graph always shares zero literal high cells, same-special impossible.
for l in open(sys.argv[1]):
 if l.startswith('edge '):
  _,a,b,*rest=l.split();E[1,1,0].add((int(a),int(b)))
for l in open(sys.argv[2]):
 if not l.startswith('edge '):continue
 a,b,*z,n=map(int,l.split()[1:]);ka=1+(a>=92);kb=1+(b>=92);r=ka+kb
 rows=[[] for _ in range(r)]
 for c in z:
  ds=[]
  for _ in range(r):ds.append(c%5);c//=5
  assert c==0
  for i,x in enumerate(ds[::-1]):rows[i].append(x)
 ov=sum(rows[i]==rows[j] for i in range(ka) for j in range(ka,r))
 E[ka,kb,ov].add((a,b))
assert E[2,2,2]==set()
def possible(M):
 K=[i for i,m in enumerate(M) if m.bit_count()<=2]
 C={}
 for i,j in itertools.combinations(K,2):
  x,y=M[i],M[j];v=E[x.bit_count(),y.bit_count(),(x&y).bit_count()]
  if not v:return False
  C[i,j]=v;C[j,i]={(b,a) for a,b in v}
 if len(K)<=1:return True
 domains={i:set.intersection(*[{a for a,b in C[i,j]} for j in K if j!=i]) for i in K}
 def rec(U,A):
  if not U:return True
  i=min(U,key=lambda i:len(domains[i]))
  for a in domains[i]:
   if all((a,b) in C[i,j] for j,b in A.items()):
    A[i]=a
    if rec(U-{i},A):return True
    del A[i]
  return False
 return rec(set(K),{})
seen=set()
def gen(A,at,cap):
 if len(A)==6:
  # At most 3 physical incidences per cell, fill remaining positions later.
  t=min(tuple(sorted(p[m] for m in A)) for p in pm)
  seen.add(t);return
 for m in range(at,32):
  if m.bit_count()<=2 and A and m==A[-1]:continue
  if any((m>>j&1)>cap[j] for j in range(5)):continue
  rem=5-len(A);c=tuple(cap[j]-(m>>j&1) for j in range(5))
  if sum(c)<rem:continue
  gen(A+[m],m,c)
gen([],1,(3,)*5)
print('owner orbits',len(seen),flush=True)
keep=[]
for M in sorted(seen):
 # Universal at most two clean axes in this five-five R5 decomposition.
 # If >=3 clean, type13 triangle forces three five cells on same 3 axes;
 # remaining two high cells cover other three axes with q<=2 there. Then
 # all six known and graph-only CSP would exclude. Rather than assume it,
 # let actual physical stage enforce all clean constraints.
 if possible(M):keep.append(M)
print('owner CSP survivors',len(keep),Counter(sum(m.bit_count()<=2 for m in M) for M in keep),flush=True)
G=set()
for M in keep:
 matched=[[i for i,m in enumerate(M) if m>>h&1] for h in range(5)]
 opts=[list(itertools.combinations([i for i in range(7) if i not in S],3-len(S))) for S in matched]
 for extra in itertools.product(*opts):
  T=[0]*7
  for h,(S,X) in enumerate(zip(matched,extra)):
   for i in S+list(X):T[i]|=1<<h
  ex=T[6]
  A=tuple((T[i],M[i]) for i in range(6))
  key=min((p[ex],tuple(sorted((p[t],p[m]) for t,m in A))) for p in pm)
  G.add(key)
print('physical descriptors',len(G),flush=True)
json.dump(sorted(G),open(sys.argv[3],'w'))
