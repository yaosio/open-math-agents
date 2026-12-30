"""Target100 within a literal aligned union pool using a minimum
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
P=min(Q[::max(1,len(Q)//30)],key=score);P=sorted(P);O=sorted(V-set(P));ny=len(O)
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
# Exactly100 selected including all unblocked P.
C.exact_groups([[X[w]] for w in sorted(V)],100)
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
C.dump(sys.argv[3]);print('pool',i,n,'outsiders',ny,'incidences',score(set(P)),'parents',len(L),'vars',C.n,'clauses',len(C.C))
Path(sys.argv[3]+'.map').write_text(json.dumps(dict(parent=P,outsiders=O,X=X,overlap_parents=[sorted(q) for q in L])))
