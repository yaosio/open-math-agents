"""Disjoint perfect-ball partition of F3^4 gives a whole-branch exact pattern-count upper bound."""
from itertools import product,combinations_with_replacement,permutations
from collections import defaultdict,Counter
from math import factorial,prod,log10
import json,time
J=json.load(open('/tmp/a373-tail-star-atlas.json'))
# The linear ternary [4,2,3] perfect code, verify radius-one partition.
T=list(product(range(3),repeat=4));C=[(a,b,(a+b)%3,(a+2*b)%3) for a,b in product(range(3),repeat=2)]
assert len(C)==9 and all(sum(a!=b for a,b in zip(x,y))>=3 for i,x in enumerate(C) for y in C[i+1:])
B=[{y for y in T if sum(a!=b for a,b in zip(x,y))<=1} for x in C]
assert sum(map(len,B))==len(set().union(*B))==81 and (0,0,0,0) in C
def bad(q,M):
 for m in M:
  if any(all(a>=b for (x,y),(z,w) in zip(q,p) for a,b in [(x,z),(y,w)]) for p in set(permutations(map(tuple,m)))):return True
 return False
def conv(A,B):
 R=defaultdict(int)
 for (a,b),u in A.items():
  for (c,d),v in B.items():
   if a+c<=100:R[a+c,b+d]+=u*v
 return R
D={}
for cap in (2,3):
 P=defaultdict(int);Q=defaultdict(int);t0=time.monotonic()
 for n in range(cap+1):
  M=J[str((cap,n))]['minimal'];good=0
  for q in combinations_with_replacement(list(combinations_with_replacement(range(cap+1),2)),4):
   if bad(q,M):continue
   good+=1;w=factorial(4)//prod(factorial(v) for v in Counter(q).values())*2**sum(x!=y for x,y in q)
   s=n+sum(sum(a) for a in q);t=int(n==3)+sum(x==3 for a in q for x in a)
   P[s,t]+=w
   if n==cap:Q[s,t]+=w
  assert good==J[str((cap,n))]['profiles']-J[str((cap,n))]['bad']
  print('cap',cap,'n',n,'good profiles',good,flush=True)
 R=Q
 for _ in range(8):R=conv(R,P)
 data={t:v for (s,t),v in sorted(R.items()) if s==100};total=sum(data.values());raw=json.load(open('/tmp/a373-tail-fiber-count.json'))[str(cap)]['raw']
 print('branch',cap,'ball-choice count',sum(P.values()),'anchored',sum(Q.values()),'total log10',log10(total),'factor vs raw',raw/total,'sec',time.monotonic()-t0,flush=True)
 print([(k,round(log10(v),3)) for k,v in data.items()],flush=True);D[cap]=dict(total=total,byfull=data,ballchoices=sum(P.values()),anchored=sum(Q.values()))
json.dump(D,open('/tmp/a373-tail-ball-count.json','w'))
