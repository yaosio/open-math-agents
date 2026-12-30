"""Independent replay of global conditional-dual partial code exclusions.
Reconstruct the radius1 and two-coordinate-plane rows exactly from
specified lexicographic index ordering. Verify every positive row is
a diameter-two conflict clique, sum integer dual weights, coverage
deficit and actual compatible blockers. No reliance on optimization.
"""
import itertools as I,sys,json
W=list(I.product(range(3),repeat=7));N=len(W);ix={w:i for i,w in enumerate(W)}
def d(i,j):return sum(a!=b for a,b in zip(W[i],W[j]))
R=[]
for i,w in enumerate(W):
 row=[i]
 for j in range(7):
  for a in range(3):
   if a!=w[j]:v=list(w);v[j]=a;row.append(ix[tuple(v)])
 R.append(row)
for J in I.combinations(range(7),2):
 T=[i for i in range(7) if i not in J]
 for a in I.product(range(3),repeat=5):
  row=[]
  for v in I.product(range(3),repeat=2):
   w=[0]*7
   for j,x in zip(T,a):w[j]=x
   for j,x in zip(J,v):w[j]=x
   row.append(ix[tuple(w)])
  R.append(row)
checked=set();F=json.load(open(sys.argv[1]))
for j,r in enumerate(F):
 S=r['words'];assert len(S)==len(set(S)) and all(d(a,b)>=3 for a,b in I.combinations(S,2))
 c=[0]*N;ub=0
 for i,z in r['dual']:
  assert z>0;row=R[i]
  if i not in checked:
   assert len(row)==len(set(row)) and all(d(a,b)<=2 for a,b in I.combinations(row,2));checked.add(i)
  ub+=z
  for a in row:c[a]+=z
 assert ub==r['upper']<100*r['scale']
 low=[i for i,w in enumerate(c) if w<r['scale']]
 assert low==r['deficient'] and all(any(0<d(i,w)<=2 for w in S) for i in low)
 assert all(any(not any(0<d(i,w)<=2 for w in S if w!=v) for i in low) for v in S)
 print('VERIFIED',j,'size',len(S),'upper',ub/r['scale'],'deficit',len(low),flush=True)
print('END',len(F),'global masks',len(checked),'verified rank rows')
