from fractions import Fraction
from math import comb
from pathlib import Path
from collections import defaultdict
import re
def conv(a,b):
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return c
def polypow(a,k):
 p=[1]
 for _ in range(k):p=conv(p,a)
 return p
P=[[0]*99 for _ in range(3)]
for l in Path('strong-triple-hist.txt').read_text().splitlines():
 i,u,r,f,z=map(int,l.split())
 for j in range(f+1):P[i][7*u+r+j]+=z*comb(f,j)*2**j
# Strip trailing zeros for speed.
for p in P:
 while p and not p[-1]:p.pop()
F=730;H=[comb(6,k)*2**k for k in range(7)]+[1];N=polypow(H,14)
assert sum(N)==F**14
log=Path('strong-triple-count.log').read_text()
p=Fraction(re.search(r'probability (\d+/\d+)',log)[1]);p1=Fraction(re.search(r'overlap 1 (\d+/\d+)',log)[1]);p2=Fraction(re.search(r'overlap2 (\d+/\d+)',log)[1])
assert Fraction(sum(P[0]),F**6)==p and Fraction(sum(P[1]),F**10)==p1 and Fraction(sum(P[2]),F**8)==p2
A=conv(P[0],polypow(H,8));B0=conv(conv(P[0],P[0]),polypow(H,2));B1=conv(P[1],polypow(H,4));B2=conv(P[2],polypow(H,6))
def get(p,k):return p[k]if k<len(p)else 0
lb=0
for k,n in enumerate(N):
 E=35*get(A,k);E2=E+2*(70*get(B0,k)+315*get(B1,k)+210*get(B2,k))
 if E2:lb+=(E*E+E2-1)//E2
penalty=35*p*Fraction(re.search(r'conditional failure (\d+/\d+)',log)[1])
bound=Fraction(lb,sum(N))-penalty
print('stratified union lower',lb,'fraction',float(Fraction(lb,sum(N))),'after growth failures',float(bound),'exact',bound)
