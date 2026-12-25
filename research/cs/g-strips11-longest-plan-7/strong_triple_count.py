from fractions import Fraction
from math import comb
from itertools import product
from pathlib import Path
F=730;n=7
tot,c1,c2=Path('strong-triple-table.txt').read_text().splitlines();c1=list(map(int,c1.split()));c2=list(map(int,c2.split()))
p=Fraction(int(tot),F**6);print('strong triple probability',p,float(p),flush=True)
# One overlapping vertex, local guards share no other variable.
joint1=[(a,b,9)for a,b in product(range(9),repeat=2)]+[(9,9,1)]
v1=sum(w*x*c1[a+10*c]*c1[b+10*d]for(a,b,w),(c,d,x)in product(joint1,repeat=2))
p1=Fraction(v1,F**10)
# Two overlapping vertices; the common neighbor is the low ternary digit.
joint2=[(a,b,27)for a,b in product(range(9),repeat=2)if a%3==b%3]+[(9,9,1)]
v2=0
for (a,b,w),(c,d,x),(e,f,y),(g,h,z) in product(joint2,repeat=4):
 v2+=w*x*y*z*c2[a+10*c+100*e+1000*g]*c2[b+10*d+100*f+1000*h]
p2=Fraction(v2,F**8)
print('overlap 1',p1,float(p1),'overlap2',p2,float(p2),flush=True)
K=comb(n,3);counts={j:K*comb(3,j)*comb(n-3,3-j)//2 for j in (0,1,2)}
assert sum(counts.values())==comb(K,2)
E=K*p;E2=E+2*(counts[0]*p*p+counts[1]*p1+counts[2]*p2)
bound=E*E/E2
print('pair counts',counts,'second moment union lower',bound,float(bound),flush=True)
# Independent growth outside the strong triple.
prob={k:Fraction(F-3**(6-k),F)**2 for k in range(3,7)}
f={3:Fraction(1)}
for k in range(4,8):f[k]=1-sum(comb(k-3,j-3)*f[j]*(1-prob[j])**(k-j)for j in range(3,k))
fail=sum(comb(4,j-3)*f[j]*(1-prob[j])**(7-j)for j in range(3,6))
penalty=K*p*fail
print('conditional failure',fail,float(fail),'penalty',float(penalty),'rigorous full-space exclusion at least',bound-penalty,float(bound-penalty),flush=True)
