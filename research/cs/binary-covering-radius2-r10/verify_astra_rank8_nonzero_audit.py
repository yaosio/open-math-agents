"""Independent arithmetic check under the stronger previously proven |W_A|<=16.
Structural steps are those in Astra's report; no supplied code executed."""
from itertools import product
from collections import Counter
Q={0,64,96,112,120,128,136,144,160,192,256}
def E(t):return 2*t*t-24
for d in range(3):
 for D in range(71-3*d,78,3):
  budget=(8*D-220+24*d+60)//3
  spectra=[]
  for R in range(92,budget-39):
   for k in range((budget-R-40)//4+1):
    for n8 in range((budget-R-40-4*k)//8+1):
     f2=budget-R-4*k-8*n8
     if f2%2:continue
     F=f2//2;n0=F-n8
     n6,rem=divmod(n0-16*(d-4)-12-3*n8,2)
     if rem or min(n0,n6)<0:continue
     n4=272-F;n2=240-n6
     n1=R-1-k
     n5,rem=divmod(512*d-202+22*n1-74*k+6*(512-R),32)
     n3=512-R-n5
     if rem or min(n1,n3,n5,n2,n4)<0:continue
     odd={1:n1,3:n3,5:n5,7:k};even={0:n0,2:n2,4:n4,6:n6,8:n8}
     assert sum(odd.values())==511 and sum(even.values())==512
     assert sum(E(t)*n for t,n in odd.items())+202==512*d
     assert sum(E(t)*n for t,n in even.items())==-512*d
     P=202+2*D
     Os=202**2+sum(E(t)**2*n for t,n in odd.items());Es=sum(E(t)**2*n for t,n in even.items())
     assert Os+Es==1024*P
     C,rr=divmod(Os-Es,1024)
     if rr or C<0 or C%2:continue
     spectra.append((R,F,odd,even,C))
  good=0
  for R,F,od,ev,C in spectra:
   # Check all nonzero-M rank pairs with theorem lower bounds.
   for a,b in product(range(2,9,2),range(0,9,2)):
    if a+b<8 or (b and 202-2*D<60) or (not b and 202-2*D<66):continue
    if R < 128-(128>>(a//2)) or F<68-(64>>(a//2))-(64>>(b//2)):continue
    if (a,b)==(2,6) and R<112:continue
    if b==0 and R<120:continue
    raise AssertionError((d,D,R,F,a,b))
   # w24 energy inequality contradicts every histogram.
   assert 224-(202-2*D-46)-C>4*ev[6]+16*ev[8]
   # w16 ruled out structurally. w32 requires principal |t|7 and i>=4.
   if od[7]<5:continue
   good+=1
   # Independently enumerate numbers of unequal pairs, opposite 8s, and doubled points.
   for a in (0,1):
    for i in range(4,min(od[1],od[7]-1)+1):
     j35=112+8*a-i
     if not 0<=j35<=min(od[3],od[5]):continue
     if any(x%2 for x in (od[1]-i,od[7]-1-i,od[3]-j35,od[5]-j35)):continue
     for k in range(min(ev[0],ev[8])+1):
      if (ev[0]-k)%2 or (ev[8]-k)%2:continue
      for y in range((ev[8]-k)//2+1):
       for j in range(min(ev[2],ev[6])+1):
        if (ev[2]-j)%2 or (ev[6]-j)%2:continue
        if j+k+4*y!=128-8*a:continue
        if 9*i+j35+4*j+16*k!=240:continue
        if j+k not in Q or 120+j+k-2*j not in Q:continue
        raise AssertionError(('live',d,D,a,i,j,k,y))
  print(d,D,len(spectra),good,'PASS',flush=True)
