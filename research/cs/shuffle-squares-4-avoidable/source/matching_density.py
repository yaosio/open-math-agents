from fractions import Fraction
from functools import lru_cache
def dyck(n):
 def f(l,r,p,s,L,R):
  if r==n:
   yield s,L,R;return
  if l<n:yield from f(l+1,r,p+1,s+'U',L+[p],R)
  if r<l:yield from f(l,r+1,p+1,s+'D',L,R+[p])
 return f(0,0,0,'',[],[])
for n in range(1,12):
 best=Fraction(1);arg=None;count=0
 for s,L,R in dyck(n):
  # A minimal forbidden factor must have no proper returns to zero.
  if any(R[i]<L[i+1] for i in range(n-1)):continue
  if any(R[i]==L[i]+1 for i in range(n)) and n>1:continue # aa implies proper forbidden
  count+=1;num,den=0,1
  for i in range(n):
   for j in range(i,n):
    if L[j]>=R[i]:break
    p,q=j-i+1,R[j]-L[i]+1
    if p*den>num*q:num,den=p,q
  if num*best.denominator<den*best.numerator:
   best=Fraction(num,den);arg=s
 print(n,count,best,arg,flush=True)
