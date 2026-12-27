from odd_pair_parity import *
import json,collections,itertools
A=json.load(open('a50-order3-seven-holes.json'));F=sum(1<<x for x in A);C=collections.Counter(x^y for i,x in enumerate(A) for y in A[:i]);U={0}
for x,m in C.items():
 if m>=4:U|={z^x for z in U}
U=sorted(U);I={x:i for i,x in enumerate(U)}
fib=collections.defaultdict(list)
for a in A:
 q0=min(a^x for x in U);fib[q0].append(a)
flats=[v for v in fib.values() if len(v)==8];res=next(v for v in fib.values() if len(v)==10)
Hs=[{x^v[0] for x in v} for v in flats]
assert len(Hs)==5 and all(len(H)==8 and all(x^y in H for x in H for y in H) for H in Hs)
assert all(len(a&b)==1 for a,b in itertools.combinations(Hs,2))
# each flat convolution is a union of its cosets; odd multiplier yields odd number,
# so to have <=50 points, each of 5 flats must use one coset (otherwise >=56).
rows=[];reps=[]
for H in Hs:
 R=sorted({min(x^y for y in H) for x in U});reps.append(R)
 for v in R:rows.append(sum(1<<I[v^x] for x in H))
# fixed first two coset shifts to zero by common translation
def eliminate(rhs):
 piv={}
 for a,b in zip(rows,rhs):
  z=a|(b<<64)
  while z&((1<<64)-1):
   k=(z&((1<<64)-1)).bit_length()-1
   if k in piv:z^=piv[k]
   else:piv[k]=z;break
  else:
   if z:return None
 free=[i for i in range(64) if i not in piv]
 def complete(x):
  for i,p in sorted(piv.items()):
   if ((p&x).bit_count()%2)!=(p>>64):x^=1<<i
  return x
 b=complete(0);return b,[b^complete(1<<i) for i in free]
def toG(x):return sum(1<<U[i] for i in elems(x))
RF=sum(1<<x for x in res);checked=0;sol=0;minholes=1023;imagedims=collections.Counter();feas=0
for a,b,c in itertools.product(range(8),repeat=3):
 targets=[0,0,a,b,c]
 z=eliminate([int(j==t) for t in targets for j in range(8)])
 if z is None:continue
 feas+=1;v,B=z;base=mul(RF,toG(v));P={}
 for x in B:
  y=mul(RF,toG(x))
  while y:
   k=y.bit_length()-1
   if k in P:y^=P[k]
   else:P[k]=y;break
 imagedims[len(P)]+=1
 assert len(P)<=24
 fixed=0
 for f,R,t in zip(flats,reps,targets):
  fixed|=sum(1<<(x^R[t]) for x in f)
 cand=[base]
 for v in P.values():cand += [x^v for x in cand]
 for w in cand:
  if w.bit_count()!=10:continue
  checked+=1;Y=list(elems(w|fixed));assert len(Y)==50
  d={x^y for i,x in enumerate(Y) for y in Y[:i]};h=1023-len(d);minholes=min(minholes,h)
  if not h:sol+=1;print('SOLUTION',Y)
print('PASS',feas,'feasible shift triples, image dimensions',dict(imagedims),'weight50 candidates',checked,'minimum holes',minholes,'solutions',sol)
