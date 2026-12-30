"""Independent integer verification of scoped conditional dual block masks."""
import sys,json,itertools as I
from pathlib import Path
R=json.load(open(sys.argv[1]));V=R['words'];N=len(V);W=list(I.product(range(3),repeat=7))
def d(i,j):return sum(a!=b for a,b in zip(W[V[i]],W[V[j]]))
A=[sum(1<<j for j in range(N) if i!=j and d(i,j)>=3) for i in range(N)];U=(1<<N)-1;K=[U^(a|(1<<i)) for i,a in enumerate(A)]
def has(P,k):
 if k==0:return True
 while P.bit_count()>=k:
  b=P&-P;P-=b
  if has(P&A[b.bit_length()-1],k-1):return True
 return False
D=json.load(open(sys.argv[2]));M=json.load(open(sys.argv[3]));checked=set();deficits=[]
for r in D:
 cover=[0]*N;ub=0
 for j,v in r['dual']:
  assert v>0;q=R['rows'][j];k=R['rhs'][j]
  if j not in checked:
   assert len(q)==len(set(q)) and not has(sum(1<<i for i in q),k+1)
   checked.add(j)
  ub+=k*v
  for i in q:cover[i]+=v
 assert ub==r['upper']<100*r['scale']
 low=[i for i,w in enumerate(cover) if w<r['scale']];assert low==r['deficient'];deficits.append(sum(1<<i for i in low))
C=[]
for r in M['masks']:
 S=r['words'];j=r['dual'];assert len(S)==len(set(S)) and all(d(i,k)>=3 for i,k in I.combinations(S,2))
 q=0
 for i in S:q|=K[i]
 assert not(deficits[j]&~q)
 # Not required for soundness, but these masks were minimized.
 for v in S:
  q=0
  for i in S:
   if i!=v:q|=K[i]
  assert deficits[j]&~q
 C.append(tuple(S))
assert len(C)==len(set(C))
print('VERIFIED',len(D),'conditional duals',len(checked),'rank rows',len(C),'masks','size range',min(map(len,C)),max(map(len,C)),flush=True)
if len(sys.argv)>4:
 with open(sys.argv[4]) as r,open(sys.argv[5],'w') as f:
  p,cnf,n,m=next(r).split();print(p,cnf,n,int(m)+len(C),file=f)
  for l in r:f.write(l)
  for q in C:print(*[-i-1 for i in q],0,file=f)
