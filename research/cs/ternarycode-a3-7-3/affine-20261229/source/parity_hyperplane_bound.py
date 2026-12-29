"""Integer spectral bound for one full-support ternary parity hyperplane.
Characters on H={x:sum x_i=0} represented by a_n=0. Spectrum of e_i−e_j Cayley graph.
"""
from itertools import product
from collections import Counter
n=7;N=3**(n-1);deg=n*(n-1)
vals=[]
for x in product(range(3),repeat=n-1):
 a,b,c=[(x+(0,)).count(t) for t in range(3)];v=a*a+b*b+c*c-a*b-a*c-b*c-n;vals.append(v)
assert min(vals)==-6 and sum(vals)==0 and vals[0]==deg
print('spectrum',sorted(Counter(vals).items()),'size',N,'degree',deg)
for m in (89,90,91,92):
 # unnormalized Fourier Parseval: sum |hat|^2=N*m. For indep C sum lambda*|hat|^2=0.
 # If m not divisible by3, every character has |hat|^2>=1 (norm a^2+b^2+c^2-ab-ac-bc of root sum, nonzero).
 slack=6*N*m-(deg+6)*m*m
 floor=sum(v+6 for v in vals[1:]) if m%3 else 0
 print(m,'slack',slack,'required',floor,'not ruled out' if slack>=floor else 'impossible')
