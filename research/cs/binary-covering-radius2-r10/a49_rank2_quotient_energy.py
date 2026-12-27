"""Exact necessary signed-pair energy inequalities for phase polar rank2, q zero on radical."""
from itertools import product
from collections import Counter

# χ_u(d) with 2-bit kernel K. A has 49 points; after subtract δ0, A' signed.
def chi(u,d):return 1-2*((u&d).bit_count()&1)

def q0moment(s,z,principal):
 # W'=0, ±8; if principal frequency, 48 there.
 num=256*s-(48**2 if principal else 0)
 if num%64:return None
 b=num//64
 n=255 if principal else 256
 w=256*z-(48 if principal else 0)
 if w%8:return None
 dif=w//8
 if (b+dif)%2:return None
 pos=(b+dif)//2;neg=b-pos
 if min(pos,neg,n-b)<0:return None
 return (49**4 if principal else 0)+(n-b)+pos*9**4+neg*7**4

def q1moment(s,z):
 # W'=±4,±12, and actual W=W'+1; choose min possible # +12.
 b=2*(s-16)
 if not 0<=b<=256:return None
 # n_+4=128+32*z+b-3a, n_-4=256-b-n_+4.
 lo=max(0,(32*z+2*b-128+2)//3)
 hi=min(b,(128+32*z+b)//3)
 if lo>hi:return None
 a=lo
 c=128+32*z+b-3*a
 assert 0<=c<=256-b
 return a*13**4+(b-a)*11**4+c*5**4+(256-b-c)*3**4

for typ,U in [('hyperbolic',{3}),('elliptic',{1,2,3})]:
 stats=Counter();samples=[];minimum=None;maxcounts=Counter()
 for mask in range(16):
  p0=[sum(chi(u,d) for d in range(4) if mask>>d&1) for u in range(4)]
  for dd in product(range(1,11),repeat=3):
   # A pairs internal K directions, including visible pairs in origin fibre.
   if any(sum(1 for x in range(4) if x<(x^d) and mask>>x&1 and mask>>(x^d)&1)>dd[d-1] for d in range(1,4)):continue
   n=[49+2*sum(chi(u,d)*dd[d-1] for d in range(1,4))for u in range(4)]
   ss=[n[u]-2*p0[u]+1 for u in range(4)];zz=[a-1 for a in p0]
   M=[q1moment(ss[u],zz[u]) if u in U else q0moment(ss[u],zz[u],u==0) for u in range(4)]
   if any(x is None for x in M):continue
   stats['spectral']+=1
   # Multiply aggregate energy comparison by 4*256; mshift sum over nonzero is C49,2−∑dd.
   # m²=(M0/256−n0²)/4.
   rhs=3*(M[0]-256*n[0]**2-4*256*8*(1176-sum(dd))+4*256*16*255)
   lhs=sum(M[u]-256*n[u]**2 for u in (1,2,3))
   minimum=lhs-rhs if minimum is None else min(minimum,lhs-rhs)
   if lhs>rhs:stats['energy reject']+=1;continue
   stats['remain']+=1
   samples.append((mask,dd,lhs-rhs))
 print(typ,stats,'samples',samples[:10], 'min gap across spectral candidates',minimum)
