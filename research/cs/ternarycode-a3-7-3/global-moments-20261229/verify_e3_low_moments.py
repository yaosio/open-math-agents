"""Exact independent elementary replay of E3=769,770 exclusion for size100 ternary codes.
No optimizer or third-party data.  Sorted marginal profiles only (coordinate symmetry).
"""
from itertools import product,combinations,combinations_with_replacement
from math import comb
from fractions import Fraction
K=lambda k,d:sum((-1)**i*2**(k-i)*comb(d,i)*comb(7-d,k-i) for i in range(k+1))
# F_k = summed Fourier norm excess/6; R = summed 3D marginal square excess/2.
coef=[sum(Fraction(a*K(k,d),3) for a,k in [(15,2),(8,3),(5,6)])+108*comb(7-d,3) for d in range(3,8)]
c=sum(Fraction(a*99*K(k,0),6) for a,k in [(15,2),(8,3),(5,6)])-108*4830
assert [v-coef[-1] for v in coef]==[405,0,0,0,0] and c+coef[-1]*4950==-311430
# E3=769: RHS15 forces R=F3=0 and F2=1,F6=0 or F2=0,F6=3.
# Integer Krawtchouk constraints force one histogram with F2=F3=0.
for e5 in range(4951-769-1754):
 e4=1754;e6=4950-769-e4-e5-245;E=[769,e4,e5,e6,245]
 if e6<0:continue
 F=lambda k:Fraction(99*K(k,0)+2*sum(e*K(k,d) for d,e in enumerate(E,3)),6)
 if F(3)==0 and (F(2),F(6)) in [(1,0),(0,3)]:assert E==[769,1754,848,1334,245]
# E7=245 above from eliminating F3=0 and sum + F6 for each case; check equations directly.
assert all((a*a-a*b+b*b)%4!=2 for a,b in product(range(4),repeat=2))
# E3=770: R<=3. Every pair has at least one of five balanced 3-coordinate marginals.
# Pair cell n=9..12. Total 100. Enumerate all deficits t=12-n, sum8.
def norm(counts):
 a,b,c=counts;return a*a+b*b+c*c-a*b-b*c-c*a
mn={}
for t in product(range(4),repeat=9):
 if sum(t)!=8:continue
 n=[12-u for u in t];h=norm([sum(n[3*i:3*i+3]) for i in range(3)]);j=norm([sum(n[i::3]) for i in range(3)])
 a,b=(h-1)//3,(j-1)//3;assert (h-1)%3==0 and (j-1)%3==0
 f=9*sum(x*x for x in n)-10000-2*(h+j)-4;assert f%6==0 and f>=0
 key=tuple(sorted((a,b)));mn[key]=min(mn.get(key,10**9),f//6)
A=sorted({a for key in mn for a in key});nprofile=0;passed=0;minr=9999
for p in combinations_with_replacement(A,7):
 if not 40<=sum(p)<=50:continue
 if any((a,b) not in mn for a,b in combinations(p,2)):continue
 nprofile+=1
 r=sum(max(0,(a+b+c+mn[a,b]+mn[a,c]+mn[b,c]-21+8)//9) for a,b,c in combinations(p,3))
 minr=min(minr,r)
 if r<=3:passed+=1;print('SURVIVOR',p,r)
print('pair profiles',len(mn),'single values',A,'joint profiles',nprofile,'min R',minr,'surviving',passed)
assert passed==0
