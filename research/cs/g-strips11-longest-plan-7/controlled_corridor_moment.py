from fractions import Fraction
from itertools import combinations,product
from functools import lru_cache
from pathlib import Path
F=730;n=7;T=Path('controlled-corridor-tables.txt').read_text().splitlines()
p=[Fraction(int(T[3*g]),F**6)for g in range(8)];C1=[list(map(int,T[3*g+1].split()))for g in range(8)];C2=[list(map(int,T[3*g+2].split()))for g in range(8)]
j1=[(a,b,9)for a,b in product(range(9),repeat=2)]+[(9,9,1)]
j2=[(a,b,27)for a,b in product(range(9),repeat=2)if a%3==b%3]+[(9,9,1)]
@lru_cache(None)
def joint(h,g1,g2):
 if h==0:return p[g1]*p[g2]
 if h==1:
  return Fraction(sum(w*x*C1[g1][a+10*c]*C1[g2][b+10*d]for(a,b,w),(c,d,x)in product(j1,repeat=2)),F**10)
 v=0
 for (a,b,w),(c,d,x),(e,f,y),(g,h,z)in product(j2,repeat=4):
  v+=w*x*y*z*C2[g1][a+10*c+100*e+1000*g]*C2[g2][b+10*d+100*f+1000*h]
 return Fraction(v,F**8)
S=list(combinations(range(7),3))
for goal in (1,7,31,127):
 def gl(s):return sum((goal>>v&1)<<i for i,v in enumerate(s))
 E=sum(p[gl(s)]for s in S);E2=E
 for a,b in combinations(S,2):
  C=sorted(set(a)&set(b));aa=C+[v for v in a if v not in C];bb=C+[v for v in b if v not in C]
  ga,gb=gl(aa),gl(bb)
  if ga>gb:ga,gb=gb,ga
  E2+=2*joint(len(C),ga,gb)
 q=E**2/E2
 print('goal',goal,'local corridor event mean',float(E),'second moment',float(E2),'exclusion lower',float(q),q,flush=True)
