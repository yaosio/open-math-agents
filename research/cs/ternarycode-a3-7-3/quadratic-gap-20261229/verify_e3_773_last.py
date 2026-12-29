"""Exact final local table and centered character sum exclusion for E3=773."""
from itertools import product
from collections import defaultdict
D=defaultdict(set)
def norm(v):a,b,c=v;return a*a+b*b+c*c-a*b-a*c-b*c
for t in product(range(4),repeat=9):
 if sum(t)!=8:continue
 n=[12-v for v in t];r=[sum(n[3*i:3*i+3]) for i in range(3)];c=[sum(n[i::3]) for i in range(3)];a=(norm(r)-1)//3;b=(norm(c)-1)//3
 if (min(a,b),max(a,b)) not in ((2,2),(2,8)):continue
 s=sum(i*r[i] for i in range(3))%3;u=sum(i*c[i] for i in range(3))%3
 if sum((i-s)*(j-u)*n[3*i+j] for i in range(3) for j in range(3))%3:continue
 f=(9*sum(x*x for x in n)-10004-2*(norm(r)+norm(c)))//6
 D[min(a,b),max(a,b),f].add(n[3*s+u]);assert r[s]==(33 if a==2 else 30) and c[u]==(33 if b==2 else 30)
assert D=={(2,2,2):{10},(2,2,5):{11},(2,2,8):{12},(2,8,2):{9}},D
# F1=6*2+8=20; R=1; F6=0; 15 F2+8 F3=1527 and 5 F2+F3=444.
f2=(8*444-1527)//25;assert f2==81;f22=f2-6*2;assert f22==69
n00=(f22+28*15)//3;assert n00==163
assert (100-3*6*33+9*n00-64)%27==18
print('VERIFIED final profile contradiction: E3>=774')
