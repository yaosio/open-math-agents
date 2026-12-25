from fractions import Fraction
from math import comb
from pathlib import Path
from collections import defaultdict
import re
def conv(a,b):
 c=defaultdict(int)
 for (i,j),x in a.items():
  for (k,l),y in b.items():c[i+k,j+l]+=x*y
 return c
def rows(k):
 return {(u,r):comb(k,u)*comb(6*(k-u),r)*2**r for u in range(k+1)for r in range(6*(k-u)+1)}
P=[defaultdict(int)for _ in range(3)]
for l in Path('strong-triple-hist.txt').read_text().splitlines():
 i,u,r,f,z=map(int,l.split())
 for j in range(f+1):P[i][u,r+j]+=z*comb(f,j)*2**j
F=730;N=rows(14)
log=Path('strong-triple-count.log').read_text()
p=Fraction(re.search(r'probability (\d+/\d+)',log)[1]);p1=Fraction(re.search(r'overlap 1 (\d+/\d+)',log)[1]);p2=Fraction(re.search(r'overlap2 (\d+/\d+)',log)[1])
assert Fraction(sum(P[0].values()),F**6)==p and Fraction(sum(P[1].values()),F**10)==p1 and Fraction(sum(P[2].values()),F**8)==p2
A=conv(P[0],rows(8));B0=conv(conv(P[0],P[0]),rows(2));B1=conv(P[1],rows(4));B2=conv(P[2],rows(6))
lb=0
for k,n in N.items():
 E=35*A.get(k,0);E2=E+2*(70*B0.get(k,0)+315*B1.get(k,0)+210*B2.get(k,0))
 if E2:lb+=(E*E+E2-1)//E2
penalty=35*p*Fraction(re.search(r'conditional failure (\d+/\d+)',log)[1])
bound=Fraction(lb,sum(N.values()))-penalty
print('stratified by unconditional count and signed-guard count lower',lb,'fraction',float(Fraction(lb,sum(N.values()))),'after growth failures',float(bound),'exact',bound)
