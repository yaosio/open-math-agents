"""Independent sequential Python bitset replay of v2 of C++ edge kernel.
Every removed vertex/edge lacks required clique partner witnesses.
Greedy coloring replay uses same ordering; actual independent color classes are checked. Previous radii must be ruled out; min-repair partner lemma
and defect-cover cost are justified separately.
"""
import sys,itertools as I,time
from pathlib import Path
W=list(map(int,Path(sys.argv[1]).read_text().split()));r=int(sys.argv[2]);P=list(I.product(range(3),repeat=7));hd=lambda a,b:sum(x!=y for x,y in zip(P[a],P[b]))
bad=[(i,j) for i,j in I.combinations(range(100),2) if hd(W[i],W[j])<3];assert len(bad)==1;defect=sum(1<<i for i in bad[0])
branch=int(sys.argv[4]) if len(sys.argv)>4 else 0
force=sum(1<<i for k,i in enumerate(bad[0]) if branch>>k&1)
keep=defect&~force if branch else 0
def need(m):return (m|force).bit_count() if branch else m.bit_count()+(not bool(m&defect))
def bits(q):
 while q:
  b=q&-q;q^=b;yield b.bit_length()-1
V=[];M=[];raw=0;S=set(W)
for x in range(2187):
 if x in S:continue
 m=sum(1<<j for j,w in enumerate(W) if hd(x,w)<3);assert m
 if m.bit_count()>r:continue
 raw+=1
 if m&keep or need(m)>r:continue
 V.append(x);M.append(m)
N=len(V);G=[sum(1<<i for i,m in enumerate(M) if m>>d&1) for d in range(100)]
# independent distance matrix from vectorized arithmetic, graph constructed
# lexicographically without using C++ adjacency or counters
import numpy as np
Z=np.array([P[x] for x in V],dtype=np.int8);D=np.count_nonzero(Z[:,None,:]!=Z[None,:,:],axis=2)>=3
A=[0]*N
for i in range(N):
 for j in np.flatnonzero(D[i,i+1:])+i+1:
  j=int(j)
  if need(M[i]|M[j])<=r:A[i]|=1<<j;A[j]|=1<<i
live=(1<<N)-1;rounds=0;edges0=sum(x.bit_count() for x in A)//2
# Sequential replay for v2, because greedy coloring upper bound can
# depend on deletion order; every color class independently checked.
while True:
 rounds+=1;dead=0;de=0
 for i in range(N):
  if not(live>>i&1):continue
  v=A[i]&live
  if v.bit_count()<r-1 or any(not(v&G[d]) for d in bits(M[i]&~defect)):live&=~(1<<i);dead+=1
 for i in range(N):
  if not(live>>i&1):continue
  for j in list(bits(A[i]&live&~((1<<(i+1))-1))):
   U=M[i]|M[j];once=(M[i]^M[j])&~defect;missing=once;pool=[];truncated=False
   for z in bits(A[i]&A[j]&live):
    if need(U|M[z])>r:continue
    pool.append(z);missing&=~M[z]
    if len(pool)>=128 and len(pool)>=r-2 and not missing:truncated=True;break
   ok=len(pool)>=r-2 and not missing and (r>2 or not once)
   if ok and not truncated and r>2:
    # Construct actual proper coloring by greedily extracting classes.
    todo=pool;classes=[]
    while todo and len(classes)<r-2:
     ind=[];remaining=[]
     for z in todo:
      if any(A[z]>>v&1 for v in ind):remaining.append(z)
      else:ind.append(z)
     assert all(not(A[a]>>b&1) for a,b in I.combinations(ind,2))
     classes.append(ind);todo=remaining
    if not todo and len(classes)<r-2:ok=False
   if not ok:A[i]&=~(1<<j);A[j]&=~(1<<i);de+=1
 print('round',rounds,'removed',dead,'edges',de,'live',live.bit_count(),flush=True)
 if not dead and not de:break
Q=list(bits(live));T=[V[i] for i in Q];expected=Path(sys.argv[3]).read_text().splitlines();a,b,c,e,d,g=map(int,expected[0].split());assert (a,b,c,e)==(raw,N,len(Q),edges0);assert T==list(map(int,expected[1].split()))
for i,z in enumerate(Q):
 v=sum(1<<j for j,t in enumerate(Q) if A[z]>>t&1);q=sum(int(s,16)<<(64*k) for k,s in enumerate(expected[i+2].split()));assert v==q
print('INDEPENDENT FIXED POINT VERIFIED',len(Q),'vertices',sum((A[i]&live).bit_count() for i in Q)//2,'edges')
