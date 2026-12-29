"""Four outlier profiles outside fixed parity hyperplane H={sum=1}, modulo coordinate perms, outlier relabeling, and translating any outlier to0 followed if necessary by common sign reversal."""
from itertools import product,permutations
from collections import Counter
W=list(product(range(3),repeat=6));zero=(0,)*6;d=lambda a,b:sum(x!=y for x,y in zip(a,b));O=[w for w in W if sum(w)%3!=1 and d(w,zero)>=3];Z=sorted({tuple(sorted(w)) for w in O});Q=[]
for z in Z:
 for w in O:
  if d(w,z)>=3 and not any(z[i]==z[i+1] and w[i]>w[i+1] for i in range(5)):Q.append((z,w))
assert len(Q)==791
# normalized ordered coordinate-column multisets, canonical under choosing any of 4 outliers as first.
def flip(profile,anchor,other):
 t=profile[anchor];s=sum(t)%3;sgn=1 if s==0 else 2;assert s in (0,2)
 return tuple(sorted(tuple((sgn*(profile[q][j]-t[j]))%3 for q in other) for j in range(6)))
R=set();raw=0
# Instead of canonicalizing 24 ways per profile, orbit-mark by generating the 24 images and choosing min only if unseen.
seen=set();orders=[(a,p) for a in range(4) for p in permutations([j for j in range(4) if j!=a])]
for z,w in Q:
 for v in O:
  if d(v,z)<3 or d(v,w)<3:continue
  if any(z[i]==z[i+1] and w[i]==w[i+1] and v[i]>v[i+1] for i in range(5)):continue
  raw+=1;key=tuple(zip(z,w,v));
  if key in seen:continue
  A=(zero,z,w,v);images={flip(A,a,p) for a,p in orders};seen.update(images);R.add(min(images))
print('raw coordinate profiles',raw,'canonical',len(R),'covered images',len(seen),flush=True);assert len(seen)==raw
open('/tmp/a373-four-outlier-profiles.txt','w').write('\n'.join(' '.join(''.join(map(str,x)) for x in zip(*k)) for k in sorted(R))+'\n')
