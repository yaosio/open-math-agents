"""Learn a candidate weighted potential on the bipartite graph of
compatible rank cuts. Exploratory LP only; test before any theorem."""
import itertools,random,collections,time,numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,vstack
from functools import lru_cache
from projection_bound import below,bits,add,solved
K=[(a,b)for a in range(16)for b in range(a,16-a)]
idx={x:i+16 for i,x in enumerate(K)};dim=16+len(K)
@lru_cache(maxsize=60000)
def feat(P,k):
 n=len(P);B=below(P);full=(1<<n)-1;v=np.zeros(dim,dtype=np.int64);upper={}
 for L0 in itertools.combinations(range(n),k-1):
  L=sum(1<<x for x in L0)
  if any(B[x]&~L for x in L0):continue
  U=full^L;mins=[x for x in bits(U) if not B[x]&U];maxL=sum(1<<x for x in bits(L) if not P[x]&L)
  a=len(mins)-1
  v[a]+=1
  for e in mins:
   b=(maxL&~B[e]).bit_count()
   v[idx[tuple(sorted((a,b)))]]+=1
   lowerPlus=L|1<<e
   if lowerPlus not in upper:upper[lowerPlus]=b;v[b]+=1
   else:assert upper[lowerPlus]==b
 return v
def pairs(P):
 B=below(P);C=[(P[i],B[i])for i in range(len(P))];seen=set()
 for i in range(len(P)):
  for j in range(i+1,len(P)):
   if (P[i]|B[i])>>j&1:continue
   z=tuple(sorted((C[i],C[j])))
   if z in seen:continue
   seen.add(z);yield i,j
r=random.Random(20261224);sample=[]
for n in range(3,17):
 ks=range(1,(n+1)//2+1) if n<=10 else (2,(n+1)//2)
 for k in ks:
  sample.append(((0,)*n,k))
  for _ in range(8 if n<=10 else 4):
   P=(0,)*n
   for z in range(r.randint(1 if n<=10 else n,n*n//3)):
    ps=list(pairs(P))
    if not ps:break
    a,b=r.choice(ps)
    if r.randrange(2):a,b=b,a
    P=add(P,a,b)
   sample.append((P,k))
C=set();S=set();t=time.monotonic()
for q,(P,k) in enumerate(sample):
 H=feat(P,k);S.add(tuple(H.tolist()))
 if solved(P,k):continue
 for i,j in pairs(P):
  A=feat(add(P,i,j),k);B=feat(add(P,j,i),k)
  C.add(tuple((H-A-B).tolist()));S.add(tuple(A.tolist()));S.add(tuple(B.tolist()))
 if q%100==0:print('sample',q,'constraints',len(C),'time',time.monotonic()-t,flush=True)
A=np.array(list(C),dtype=float);S=-np.array(list(S),dtype=float);A=np.vstack([A,S])
# Parametric coefficients can have mixed signs, but sampled total weight must be nonnegative.
# Root normalizer: 2 vertex weights and one edge weight at a solved state.
eq=feat((0,),1).astype(float)
root=feat((0,)*16,8).astype(float)
scale=np.array([2**i for i in range(16)]+[2**(a+b)for a,b in K],dtype=float)
A*=scale;norm=np.maximum(np.abs(A).max(axis=1),1);A/=norm[:,None]
eq*=scale;root*=scale
res=linprog(-root/2**28,A_ub=csr_matrix(A),b_ub=np.zeros(len(A)),A_eq=eq[None,:],b_eq=[1.0],
 bounds=[(-1,1)]*dim,method='highs')
print('LP',res.message,'time',time.monotonic()-t,'constraints',len(C),'positive',len(S),flush=True)
if res.success:
 w=res.x*scale;W=root@res.x
 print('root weight',W,'log2',np.log2(W),'coefficients',w.tolist(),flush=True)
 # exact independent random validation: some n=16 sparser states and many small ones
 violations=0;worst=0;example=None
 for n in range(4,15):
  k=(n+1)//2
  for _ in range(30):
   P=(0,)*n
   for __ in range(r.randint(1,n*n//3)):
    ps=list(pairs(P))
    if not ps:break
    a,b=r.choice(ps)
    if r.randrange(2):a,b=b,a
    P=add(P,a,b)
   H=feat(P,k)@w
   for i,j in pairs(P):
    a=feat(add(P,i,j),k)@w;b=feat(add(P,j,i),k)@w
    # both sum and stronger actual adversary condition
    v=H-2*max(a,b)
    if v>1e-6:violations+=1
    if v>worst:worst=v;example=(P,k,i,j,H,a,b)
 print('independent max-adversary violations',violations,'worst',worst,'example',example,flush=True)
