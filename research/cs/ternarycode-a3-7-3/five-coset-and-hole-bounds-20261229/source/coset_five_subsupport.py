"""Use the exact four-coset upper bounds and affine-face bounds to constrain
all occupancies in a hypothetical five-coset size100 code."""
from coset_five_normalization import *
G=[]
for q in permutations(base):
 A=[sub(q[j],q[0]) for j in (1,2,3)]
 G.append(tuple(ix[norm(trans(A,p))] for p in P))
assert len(set(G))==24
caps={tuple(r['s']):r['upper'] for r in json.load(open('/tmp/a373-coset-tetra-upper.json'))}
def cap4(T,s):
 # A spanning four-set can be mapped to standard tetrahedron; otherwise
 # contained in an ambient affine hyperplane. H support is exact.
 q=T;A=[sub(q[j],q[0]) for j in (1,2,3)];X={trans(A,v):v for v in F}
 if len(X)==27:
  u=sorted(ix[norm(X[P[i]])] for i in s)
  c=min(tuple(sorted(g[i] for i in u)) for g in G)
  return caps.get(c,81)
 normal=[v for v in P if len({sum(a*b for a,b in zip(v,w))%3 for w in T})==1]
 assert normal
 weight=min(sum(sum(a*b for a,b in zip(v,P[i]))%3!=0 for i in s) for v in normal)
 return 81 if weight<=5 else 90 if weight==7 else 94
def lower(T,s):
 return [100-cap4([u for j,u in enumerate(T) if j!=i],s) for i in range(5)]
if __name__=='__main__':
 J=json.load(open('/tmp/a373-coset-five-normalization.json'))
 for i in (129,146):
  r=J[i];T=base+[tuple(r['type'])];s=tuple(r['s']);print(i,'strong lower',lower(T,s))
 out=[]
 for i,r in enumerate(J):
  if r['kind']!='live':continue
  T=base+[tuple(r['type'])];s=tuple(r['s']);out.append((i,lower(T,s)))
 json.dump(out,open('/tmp/a373-coset-five-subapo.json','w'))
 print('all lower bound sums', {k:sum(sum(x[1])==k for x in out) for k in sorted({sum(x[1]) for x in out})})

def strong_constraints(T,s):
 R={(tuple(r),81) for r in ballrows(T,s)}
 for v in P:
  support=sum(sum(a*b for a,b in zip(v,P[i]))%3!=0 for i in s)
  cap=81 if support<=5 else 90 if support==7 else 94
  for c in range(3):R.add((tuple(int(sum(a*b for a,b in zip(v,u))%3==c) for u in T),cap))
 for i in range(5):R.add((tuple(int(j!=i) for j in range(5)),cap4([u for j,u in enumerate(T) if j!=i],s)))
 return sorted(R)
COMPS={}
def counts_strong(T,s):
 R=strong_constraints(T,s)
 lo=np.array([max([1]+[100-cap for row,cap in R if sum(row)==4 and not row[j]]) for j in range(5)],dtype=np.int64)
 M=100-int(lo.sum())
 if M<0:return np.empty((0,5),np.int64),lo
 if M not in COMPS:
  import itertools
  it=combinations(range(M+4),4);D=[]
  while True:
   l=list(itertools.islice(it,100000))
   if not l:break
   Z=np.diff(np.column_stack([np.full(len(l),-1),np.array(l,dtype=np.int64),np.full(len(l),M+4)]),axis=1)-1
   D.append(Z.astype(np.uint8))
  COMPS[M]=np.concatenate(D)
 C=COMPS[M]+lo.astype(np.uint8);ok=np.all(C<=81,axis=1)
 for row,cap in R:
  if sum(row)==4:continue # exact lo covers these
  if sum(row)==5:
   if cap<100:ok[:]=False
   continue
  ids=[j for j in range(5) if row[j]]
  if ids:ok&=C[:,ids].sum(axis=1)<=cap
 return C[ok].astype(np.int64),lo
