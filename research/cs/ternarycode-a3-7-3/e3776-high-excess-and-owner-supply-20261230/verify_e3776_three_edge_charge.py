"""Independent direct sign enumeration for p=(5,...,5) so all six-axis
diagonal sums are0. Every nonzero graph with <=3 edges costs at least
180 in F6; exact costs by graph size 240,192,180. Normalize no signs
or coordinate isometries, enumerate all cases."""
from itertools import combinations,product
E=list(combinations(range(7),2))
for n,ref in [(1,240),(2,192),(3,180)]:
 best=999
 for edges in combinations(E,n):
  for signs in product((1,-1),repeat=n):
   s=0
   for omit in range(7):
    fix=1 if omit==0 else 0;free=[i for i in range(7) if i!=omit and i!=fix]
    for v in product((1,-1),repeat=5):
     x=[1]*7
     for i,a in zip(free,v):x[i]=a
     q=sum(2*a*x[i]*x[j] for a,(i,j) in zip(signs,edges) if omit not in (i,j))%3
     s+=(2 if q==1 else 1 if q==2 else 0)
   best=min(best,s)
 assert best==ref
 print(n,best)
