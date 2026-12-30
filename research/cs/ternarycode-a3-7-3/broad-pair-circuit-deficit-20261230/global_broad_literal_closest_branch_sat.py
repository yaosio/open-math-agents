"""Matching-encoded target100 within a literal aligned union pool using a minimum
augmentation circuit relative to a valid99 parent P. All selected
outsiders independent, z_j iff any selected outsider blocks parent j.
Selected old words are exactly those with z=false. Minimal circuit
forces every hit blocker to have >=2 selected outsider neighbors.
Any actual100 in pool has such a minimal surplus-one circuit. Optional
verified overlap caps from every screened valid99 parent are genuine
target-only necessary conditions. No assumptions on arbitrary codes."""
import sys,json,collections,itertools as I,random
from pathlib import Path
from cnf_counter import CNF
from global_unrestricted_anticode_conditional_dual import K,N,bits
f=open(sys.argv[1]);next(f);G=collections.defaultdict(list)
for l in f:
 i,*S=map(int,l.split());G[i].append(set(S))
i=int(sys.argv[2]);Q=G[i];V=set().union(*Q);n=len(V)
# Pick a literal parent with minimum outsider blocker incidences, subject
# to diverse profile. All parents are valid; this only chooses coordinates.
def score(P):
 return sum(sum(K[x]>>w&1 for w in P) for x in V-P)
chosen=int(sys.argv[5]);P=sorted(Q[chosen]);O=sorted(V-set(P));ny=len(O)
C=CNF(ny+99);Y={w:j+1 for j,w in enumerate(O)};Z={w:ny+j+1 for j,w in enumerate(P)}
X={**Y,**{w:-z for w,z in Z.items()}}
for a,b in I.combinations(O,2):
 if K[a]>>b&1:C.add(-Y[a],-Y[b])
for w in P:
 A=[Y[x] for x in O if K[w]>>x&1];z=Z[w]
 for y in A:C.add(-y,z)
 C.add(-z,*A)
 # z implies at least two neighbors: no one-hit blocker in minimum
 # surplus augmentation. With degree0/1 this forces z false.
 for y in A:C.add(-z,*[v for v in A if v!=y])
# Minimal Hall circuit: deleting any one added outsider leaves a
# perfect matching onto the removed blockers. Encode that matching and
# exactly one unmatched selected outsider instead of a large 100-count.
# Every selected outsider chooses one matched blocker or the unmatched
# flag; each removed blocker receives exactly one selected match.
M={};F={x:C.var() for x in O}
for x in O:
 for w in P:
  if K[x]>>w&1:M[x,w]=C.var()
for x in O:
 A=[v for (y,w),v in M.items() if x==y]+[F[x]]
 C.add(-Y[x],*A)
 for a in A:C.add(-a,Y[x])
 for a,b in I.combinations(A,2):C.add(-a,-b)
for w in P:
 A=[v for (x,u),v in M.items() if u==w]
 C.add(-Z[w],*A)
 for a in A:C.add(-a,Z[w])
 for a,b in I.combinations(A,2):C.add(-a,-b)
# For a minimum circuit every deleted outsider admits a perfect
# matching of the others. Choose the smallest selected outsider to
# be the sole unmatched flag without losing any feasible circuit.
for x in O:
 for y in O:
  if y>=x:break
  C.add(-F[x],-Y[y])
# Lexicographically smallest matching excludes any improving 2-switch.
# The matching is auxiliary; swapping two assignments changes no
# selected set, deleted blocker set, or overlap constraint.
for x,y in I.combinations(O,2):
 B=[w for w in P if (x,w) in M and (y,w) in M]
 for a,b in I.combinations(B,2):C.add(-M[x,b],-M[y,a])
C.add(*F.values())
C.atmost(list(F.values()),1)
# Every screened parent has overlap<=92, so at least 7 missing.
# Use the central P plus a handful of maximally diverse/highly aligned
# parents; omitted constraints weaken the model safely.
cap=int(sys.argv[4]);L=[set(P)];Q2=[q for q in Q if q!=set(P)]
high=sorted(Q2,key=lambda q:-len(q&set(P)))[:cap//3]
for q in high:
 if q not in L:L.append(q)
while len(L)<cap and Q2:
 q=max(Q2,key=lambda q:min(len(q^v) for v in L));L.append(q);Q2.remove(q)
for q in L:
 a=[[-X[w]] for w in sorted(q)];k=7
 while len(a)>1:
  a.sort(key=len);u,v=a[:2];a=a[2:]+[C.merge_unary(u,v,k)]
 C.add(a[0][-1])
# Conditional closest-parent branch. A 100-code whose overlap
# with P is maximal among known Q must meet every comparison
# sum(Y[A])+sum(Z[B]) <= |A|, where A=Q-P, B=P-Q.
# If a chosen small subset U of A already hits enough B to violate,
# forbid U directly. This is a necessary condition ONLY for this
# closest-parent branch. Exact full comparison for 32 nearest Q.
Cands=set();Diff=[]
for q in Q:
 A=sorted(q-set(P));B=sorted(set(P)-q);k=len(A)
 if not k:continue
 assert len(B)==k;Diff.append((k,A,B))
 if k>10:continue
 H=sum(1<<w for w in B)
 for h in range(1,min(3,k)+1):
  for U in I.combinations(A,h):
   U0=0
   for x in U:U0|=K[x]&H
   if h+U0.bit_count()>k:Cands.add(U)
small=[]
for U in sorted(Cands,key=lambda u:(len(u),u)):
 if any(set(v)<=set(U) for v in small):continue
 small.append(U);C.add(*[-Y[x] for x in U])
for k,A,B in sorted(Diff)[:32]:
 C.atmost([Y[x] for x in A]+[Z[w] for w in B],k)
print('closest branch',chosen,'minimal small clauses',len(small),'hist',collections.Counter(map(len,small)))
C.dump(sys.argv[3]);print('pool',i,n,'outsiders',ny,'incidences',score(set(P)),'parents',len(L),'vars',C.n,'clauses',len(C.C))
Path(sys.argv[3]+'.map').write_text(json.dumps(dict(parent=P,outsiders=O,X=X,overlap_parents=[sorted(q) for q in L])))
