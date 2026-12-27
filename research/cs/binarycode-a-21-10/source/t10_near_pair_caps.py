# General exact moment/geometry bounds on the number t of distance-20 pairs.
from math import comb

def choose(n,k):return comb(n,k) if 0<=k<=n else 0
# d16 graph degree <=4; any degree4 vertex has only degree<=2 neighbors
# by a seven-vertex positive weighted double-star norm contradiction.
# Therefore edge count <= floor(3m/2). Sum vector norm gives stronger bound for small odd m.
import sys
for t in [10]:
 s=43-2*t;es=(21*(s*s//4)-10*comb(s,2))//2;need=(1155-336-40*t+1)//2
 raw=0;pass2=0;pass3=0;distset=set();maxR=0
 for r in range(min(s//2,es//4)+1):
  m=s-2*r
  max3=min((es-4*r)//3,3*m//2,(m*m+20*m-21)//24,{13:16,15:19,17:22,19:25,21:29,23:33}.get(m,1000))
  for p3 in range(max3+1):
   for p2 in range((es-4*r-3*p3)//2+1):
    R=12*r+6*p3+2*p2;maxR=max(maxR,R)
    if R<need:continue
    # p1 includes all pair-involved distance12 plus singleton distance12.
    # Upper/lower ordinary counts only; we may overapproximate singleton p1.
    Smin=max(5*t+4*r+3*p3+2*p2,1155-40*t-2*R)
    for S in range(Smin,337):
     p1=S-5*t-4*r-3*p3-2*p2;L=S+40*t+2*R-1155
     if p1<0 or p1+p2+p3+r+t>903:continue
     raw+=1
     if S%2 and S>315 and 2*L<S-315:continue
     if S==336 and L<3:continue
     pass2+=1
     T3=39130+72*p1+48*p2-200*p3-800*r-1880*t
     B=min(choose(21-q,3)+choose(q,2)*(21-q) for q in range(S%2,min(21,336-S)+1,2))
     if T3<1330+8*max(0,B-19*L):continue
     pass3+=1;distset.add((p1,p2,p3,r,t))
 print('shapes',sorted(set((r,p3,p2)for p1,p2,p3,r,t in distset)))
 print('t',t,'s',s,'es',es,'Rmax',maxR,'Rneed',need,'raw',raw,'K2parityPass',pass2,'K3Pass',pass3,flush=True)

