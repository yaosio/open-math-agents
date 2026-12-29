"""Exact one-extra-word augmentation of ALL maximum independent mixtures
of two valid 99-code parents. Perfect matching makes every pair a Boolean
choice; cross edges impose implications. Forcing away neighbors of a target
extra word is feasible iff implication closure of forced-left intersects
no forced-right. One Boolean DAG closure, not explicit mixture enumeration."""
from hole_code_recombine import F,D,bad,validate,save
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching,connected_components
import numpy as np,json,time,sys,itertools
from pathlib import Path
P=[frozenset(w) for w in json.load(open('/tmp/a373-recombined-99-codes.json'))]
nP=int(sys.argv[1]);P=P[:nP];assert all(len(q)==99 for q in P)
def aug(A,B):
 common=A&B;L=sorted(A-common);R=sorted(B-common);n=len(L);assert len(R)==n
 if not n:return 0,0
 G=bad[np.ix_(L,R)];match=maximum_bipartite_matching(csr_matrix(G),perm_type='column')
 if np.any(match<0):
  from hole_code_recombine import recombine
  recombine(A,B,False);raise AssertionError('would have found witness')
 R=[R[j] for j in match];G=G[:,match];nc,lab=connected_components(csr_matrix(G),directed=True,connection='strong')
 # Candidate extras must be compatible with EVERY common word,
 # and cannot coincide with any parent union word.
 allowed=~bad[:,list(common)].any(axis=1);allowed[list(A|B)]=False
 U=np.flatnonzero(allowed)
 if not len(U):return 0,nc
 edges=[set() for _ in range(nc)]
 for i,j in zip(*np.nonzero(G)):
  a,b=int(lab[i]),int(lab[j])
  if a!=b:edges[a].add(b)
 reach=[]
 for c in range(nc):
  z={c};st=[c]
  while st:
   for b in edges[st.pop()]:
    if b not in z:z.add(b);st.append(b)
  reach.append(sum(1<<a for a in z))
 # Each extra forces selected left where matched right is blocked;
 # forces selected right where left is blocked.
 T=bad[np.ix_(U,R)];B0=bad[np.ix_(U,L)]
 if nc<=64:
  tl=np.array([reach[int(a)] for a in lab],dtype=np.uint64);bl=np.array([1<<int(a) for a in lab],dtype=np.uint64)
  true=np.bitwise_or.reduce(T*tl,axis=1);false=np.bitwise_or.reduce(B0*bl,axis=1);wins=np.flatnonzero((true&false)==0)
  if len(wins):
   j=int(wins[0]);z=int(true[j]);Q=common|{L[i] for i in range(n) if z>>int(lab[i])&1}|{R[i] for i in range(n) if not(z>>int(lab[i])&1)}
   assert len(Q)==99;save(Q|{int(U[j])})
 else:
  for j,w in enumerate(U):
   true=0;false=0
   for i in np.flatnonzero(T[j]):true|=reach[lab[i]]
   for i in np.flatnonzero(B0[j]):false|=1<<int(lab[i])
   if not true&false:
    Q=common|{L[i] for i in range(n) if true>>int(lab[i])&1}|{R[i] for i in range(n) if not(true>>int(lab[i])&1)};save(Q|{int(w)})
 return len(U),nc
if __name__=='__main__':
 t=time.monotonic();total=0;extras=0;maxnc=0
 # Most promising: original distinct parents first (67).
 for i,j in itertools.combinations(range(len(P)),2):
  q,nc=aug(P[i],P[j]);total+=1;extras+=q;maxnc=max(maxnc,nc)
  if total%1000==0:print('pairs',total,'eligible extra tests',extras,'max SCC',maxnc,'elapsed',time.monotonic()-t,flush=True)
 print('complete',total,'eligible extra tests',extras,'max SCC',maxnc,'elapsed',time.monotonic()-t,flush=True)
