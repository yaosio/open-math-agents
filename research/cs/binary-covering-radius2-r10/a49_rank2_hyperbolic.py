"""Tighten rank2 hyperbolic with all line quotients, individual energy and Kurz."""
from itertools import product
from collections import Counter
from a49_rank2_quotient_energy import chi,q0moment

M=256
stats=Counter();survivors=[]
for mask in range(16):
 b=[int(bool(mask>>i&1))for i in range(4)]
 # Kernels h1,h2: quotient spectrum entirely q=0. Positive p' is
 # projective by Kurz; if 0 in A then each h must belong to A and
 # m_A(h)=1. If 0 absent, h cannot belong to A, else no h pair.
 if b[0]:
  if b[1]!=1 or b[2]!=1 or b[3]:continue
 elif b[1] or b[2]:continue
 f=[sum(chi(u,d)*b[d]for d in range(4))for u in range(4)]
 for dd in product(range(1,11),repeat=3):
  if b[0] and dd[:2]!=(1,1):continue
  if any(sum(b[x]*b[x^d] for x in range(4))>2*dd[d-1] for d in (1,2,3)):continue
  n=[49+2*sum(chi(u,d)*dd[d-1]for d in (1,2,3)) for u in range(4)]
  s=[n[u]-2*f[u]+1 for u in range(4)];z=[x-1 for x in f]
  H=[q0moment(s[u],z[u],u==0)for u in range(3)]
  if any(x is None for x in H):continue
  B=2*(s[3]-16)
  if not 0<=B<=256:continue
  lo=max(0,(32*z[3]+2*B-128+2)//3);hi=min(B,(128+32*z[3]+B)//3)
  for a in range(lo,hi+1):
   c=128+32*z[3]+B-3*a
   H3=a*13**4+(B-a)*11**4+c*5**4+(256-B-c)*3**4
   HH=H+[H3];stats['candidate']+=1
   # size4 kernel, enforce per-character and aggregate inequalities
   R=HH[0]-256*n[0]**2-32*256*(1176-sum(dd))+64*256*255
   vals=[HH[u]-256*n[u]**2 for u in (1,2,3)]
   if max(vals)>R or sum(vals)>3*R:stats['K4 reject']+=1;continue
   # three two-lift quotients
   ok=True
   for h in (1,2,3):
    U=[u for u in range(4)if chi(u,h)==1];V=[u for u in range(4)if chi(u,h)==-1]
    m=dd[h-1]
    lhs=sum(HH[u]for u in V)-512*(49-2*m)**2
    rhs=sum(HH[u]for u in U)-512*(49+2*m)**2-16*512*(1176-m)+16*512*511
    if lhs>rhs:ok=False;break
   if not ok:stats['K2 reject']+=1;continue
   survivors.append((mask,dd,a,B,H,vals,R))
print(stats,'remain',len(survivors));print('cases',Counter(s[0]for s in survivors))
print('survivors',survivors[:25])
