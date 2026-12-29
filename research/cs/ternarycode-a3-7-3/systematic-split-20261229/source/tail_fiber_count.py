"""Exact upper counts for global 81-fiber occupancy patterns in both exhaustive branches."""
from itertools import product
from collections import defaultdict
import math,json,time
T=list(product(range(3),repeat=2));E=[[j for j,q in enumerate(T) if sum(a!=b for a,b in zip(p,q))==1] for p in T]
def conv(A,B):
 C=defaultdict(int)
 for (a,b),x in A.items():
  for (c,d),y in B.items():
   if a+c<=100:C[a+c,b+d]+=x*y
 return C
def power(A,k):
 B={(0,0):1}
 for _ in range(k):B=conv(A,B)
 return B
def poly(cap):
 P=defaultdict(int);Q=defaultdict(int);t=time.monotonic()
 for a in product(range(cap+1),repeat=9):
  s=sum(a);n=a.count(3)
  if s>18:continue
  if any(7*a[i]+sum(a[j] for j in E[i])>27 for i in range(9)):continue
  # In triple branch, full neighbors in an occupied plane obey exact global local caps.
  if cap==3 and any(sum(a[j]==3 for j in E[i])>(7 if a[i]==0 else 4 if a[i]==1 else 2) for i in range(9)):continue
  P[s,n]+=1
  if a[0]==cap:Q[s,n]+=1
 print('cap',cap,'block choices',sum(P.values()),'anchored',sum(Q.values()),'sec',time.monotonic()-t,flush=True)
 return P,Q
D={}
for cap in [2,3]:
 P,Q=poly(cap);raw=power({(i,int(i==3)):1 for i in range(cap+1)},80)
 raw=sum(v for (k,t),v in raw.items() if k==100-cap)
 # group three 2D blocks per fixed suffix coord slice; enforce published slice max38.
 S={q:v for q,v in power(P,3).items() if 24<=q[0]<=38}
 A={q:v for q,v in conv(Q,power(P,2)).items() if 24<=q[0]<=38}
 R=conv(A,power(S,2));by={t:v for (s,t),v in R.items() if s==100};total=sum(by.values())
 print('branch',cap,'raw pattern log10',math.log10(raw),'upper pattern log10',math.log10(total),'factor',raw/total,flush=True)
 print('by full',[(k,round(math.log10(v),3)) for k,v in sorted(by.items())],flush=True)
 D[cap]=dict(raw=raw,total=total,full_counts=by)
json.dump(D,open('/tmp/a373-tail-fiber-count.json','w'),indent=2)
