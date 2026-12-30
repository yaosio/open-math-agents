"""Independent synchronous-round Python bitset replay of C++ edge kernel.
Every removed vertex/edge lacks required clique partner witnesses.
Greatest fixed-point comparison independent of sequential deletion
order. Previous radii must be ruled out; min-repair partner lemma
and defect-cover cost are justified separately.
"""
import sys,itertools as I,time
from pathlib import Path
W=list(map(int,Path(sys.argv[1]).read_text().split()));r=int(sys.argv[2]);P=list(I.product(range(3),repeat=7));hd=lambda a,b:sum(x!=y for x,y in zip(P[a],P[b]))
bad=[(i,j) for i,j in I.combinations(range(100),2) if hd(W[i],W[j])<3];assert len(bad)==1;defect=sum(1<<i for i in bad[0])
def need(m):return m.bit_count()+(not bool(m&defect))
def bits(q):
 while q:
  b=q&-q;q^=b;yield b.bit_length()-1
V=[];M=[];raw=0;S=set(W)
for x in range(2187):
 if x in S:continue
 m=sum(1<<j for j,w in enumerate(W) if hd(x,w)<3);assert m
 if m.bit_count()>r:continue
 raw+=1
 if need(m)>r:continue
 V.append(x);M.append(m)
N=len(V);G=[sum(1<<i for i,m in enumerate(M) if m>>d&1) for d in range(100)]
# independent distance matrix from vectorized arithmetic, graph constructed
# lexicographically without using C++ adjacency or counters
import numpy as np
Z=np.array([P[x] for x in V],dtype=np.int8).reshape((-1,7));D=np.count_nonzero(Z[:,None,:]!=Z[None,:,:],axis=2)>=3
A=[0]*N
for i in range(N):
 for j in np.flatnonzero(D[i,i+1:])+i+1:
  j=int(j)
  if need(M[i]|M[j])<=r:A[i]|=1<<j;A[j]|=1<<i
live=(1<<N)-1;rounds=0;edges0=sum(x.bit_count() for x in A)//2
while True:
 rounds+=1;dead=set()
 for i in bits(live):
  v=A[i]&live
  if v.bit_count()<r-1 or any(not(v&G[d]) for d in bits(M[i]&~defect)):dead.add(i)
 for i in dead:live&=~(1<<i)
 E=[]
 for i in bits(live):
  for j in bits(A[i]&live&~((1<<(i+1))-1)):
   v=A[i]&A[j]&live;once=(M[i]^M[j])&~defect;union=M[i]|M[j]
   if v.bit_count()<r-2 or (r<=2 and once):E.append((i,j));continue
   if any(not any(need(union|M[z])<=r for z in bits(v&G[d])) for d in bits(once)):E.append((i,j))
 for i,j in E:A[i]&=~(1<<j);A[j]&=~(1<<i)
 print('round',rounds,'removed',len(dead),'edges',len(E),'live',live.bit_count(),flush=True)
 if not dead and not E:break
Q=list(bits(live));T=[V[i] for i in Q];expected=Path(sys.argv[3]).read_text().splitlines();a,b,c,e,d,g=map(int,expected[0].split());assert (a,b,c,e)==(raw,N,len(Q),edges0);assert T==list(map(int,expected[1].split()))
for i,z in enumerate(Q):
 v=sum(1<<j for j,t in enumerate(Q) if A[z]>>t&1);q=sum(int(s,16)<<(64*k) for k,s in enumerate(expected[i+2].split()));assert v==q
print('INDEPENDENT FIXED POINT VERIFIED',len(Q),'vertices',sum((A[i]&live).bit_count() for i in Q)//2,'edges')
