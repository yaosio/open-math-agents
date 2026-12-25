"""All at-most-one cross-polarity guard per direction, modulo permuting
variables. Equality pattern of (positive guard, negative effect, negative
guard, positive effect) has at most Bell(4)=15 classes. For a template
with r named variables, fix their goal bits and the count of other ones.
Arbitrary deletions cover smaller bridge counts as well."""
import itertools,sys
from pathlib import Path
n=int(sys.argv[1]) if len(sys.argv)>1 else 7
def patterns(p=(0,)):
 if len(p)==4:yield p;return
 for x in range(min(n,max(p)+2)):yield from patterns(p+(x,))
for p in patterns():
 a,b,c,d=p;r=max(p)+1;name=''.join(map(str,p))
 A={(i,j)for i in range(2*n)for j in range(2*n)if i!=j and i%2==j%2}|{(2*a+1,2*b),(2*c,2*d+1)}
 Path('bridge-'+name+'.rules').write_text(''.join(f'{i} {j}\n'for i,j in sorted(A)))
 gs=[]
 for u in range(1<<r):
  for k in range(n-r+1):
   g=u|(((1<<k)-1)<<r)
   if g and g.bit_count()%2:gs.append(g)
 Path('bridge-'+name+'.goals').write_text(' '.join(map(str,gs))+'\n')
 print(name,r,len(A),len(gs))
