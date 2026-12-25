"""Exact weighted second-moment support bound from the intersection log."""
from fractions import Fraction
from pathlib import Path
import re,sys
s=Path(sys.argv[1]).read_text()
a=list(map(int,re.findall(r'canonical graphs (\d+)',s)));N=len(a)
I=[[0]*N for _ in range(N)]
for i,j,x in re.findall(r'intersection sum (\d+) (\d+) (\d+)',s):I[int(i)][int(j)]=int(x)
G=int(re.search(r'group (\d+)',s)[1])
B=[[Fraction(x)for x in row]+[Fraction(y)]for row,y in zip(I,a)]
for i in range(N):
 j=next(j for j in range(i,N)if B[j][i]);B[i],B[j]=B[j],B[i]
 z=B[i][i];B[i]=[x/z for x in B[i]]
 for j in range(N):
  if i!=j:
   z=B[j][i];B[j]=[x-z*y for x,y in zip(B[j],B[i])]
w=[r[-1]for r in B]
assert all(sum(x*y for x,y in zip(row,w))==z for row,z in zip(I,a))
r=G*sum(x*y for x,y in zip(a,w))
q=(r.numerator+r.denominator-1)//r.denominator
print('Optimal rational weights',*[str(x)for x in w])
print('Rigorous weighted union lower',q,'upper',G*sum(a))
