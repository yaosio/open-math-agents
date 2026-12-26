"""Exact maximum code within a union of two valid codes via bipartite matching.
The differing codewords form a bipartite conflict graph; common vertices are safe.
A minimum vertex cover (Konig) gives an exactly largest compatible union.
"""
import itertools,glob,time,collections,numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching
W=np.array(list(itertools.product(range(3),repeat=7)),np.int8); P=3**np.arange(6,-1,-1)
D=np.count_nonzero(W[:,None,:]!=W[None,:,:],axis=2);conf=D<3
def open_code(f):
 c=tuple(sorted(int(np.array(list(map(int,x.strip())))@P) for x in open(f)))
 assert len(c)==99 and min(D[a,b] for a,b in itertools.combinations(c,2))>=3
 return c
def write_code(c,f):
 assert len(set(c))==len(c) and min(D[a,b] for a,b in itertools.combinations(c,2))>=3
 with open(f,'w') as f:f.writelines(''.join(map(str,W[x]))+'\n' for x in sorted(c))
def merge(a,b):
 same=set(a)&set(b); A=np.array(sorted(set(a)-same),dtype=int); B=np.array(sorted(set(b)-same),dtype=int)
 if len(A)==0:return None
 G=conf[np.ix_(A,B)]; mt=maximum_bipartite_matching(csr_matrix(G),perm_type='column')
 count=np.count_nonzero(mt>=0)
 if count==len(A):return None
 # alternating reachability from unmatched left vertices
 zr=set();zl=set(np.flatnonzero(mt<0));Q=collections.deque(zl);reverse={int(m):i for i,m in enumerate(mt) if m>=0}
 while Q:
  i=Q.popleft()
  for j in np.flatnonzero(G[i]):
   if mt[i]==j or int(j) in zr:continue
   zr.add(int(j))
   if j in reverse and reverse[j] not in zl:zl.add(reverse[j]);Q.append(reverse[j])
 return same|{int(A[i]) for i in zl}|{int(B[j]) for j in range(len(B)) if j not in zr}
files=sorted(glob.glob('orbseed-*.txt')+glob.glob('neutral-*.txt'))
unique={}
for f in files:unique.setdefault(open_code(f),f)
codes=list(unique);t=time.time(); n=0;dist=collections.Counter()
for a,b in itertools.combinations(codes,2):
 n+=1;dist[99-len(set(a)&set(b))]+=1
 out=merge(a,b)
 if out is not None:
  print('GAIN',len(out),unique[a],unique[b],n,time.time()-t,flush=True);write_code(out,'ANSWER-crossover.txt');break
else:print('exact pairs',n,'unique seeds',len(codes),'time',time.time()-t,'range diff',min(dist),max(dist),flush=True)
