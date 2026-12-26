"""Exact lower bound on Walsh support of centroid-zero full-rank 16-point sets."""
from math import comb
from itertools import combinations
def part(n,m=1):
 if n==0:yield ();return
 for i in range(m,n+1):
  for t in part(n-i,i):yield(i,)+t
def K(n,j,k):
 return sum((-1)**i*comb(k,i)*comb(n-k,j-i)for i in range(max(0,j-(n-k)),min(j,k)+1))
for d in [8,9]:
 Q=1<<d;n=16;E=(Q*n-n*n)//16;sol=[];Bmax={}
 for p in part(n):
  dim=n-len(p)+bool(any(s%2 for s in p))
  if dim>d+1:continue
  x3=sum(comb(s,2)for s in p)
  groups=[];q=0
  for z in p:
   groups.append(tuple(range(q,q+z)));q+=z
  C=set()
  for k in range(1,5):
   for t in combinations(range(len(p)),k):
    if sum(p[i]for i in t)==4:C.add(tuple(sorted(x for i in t for x in groups[i])))
  triples={u for v in C for u in combinations(v,3)}
  Bmax[x3]=max(Bmax.get(x3,0),min(len(C),len(triples)//4))
 for x3 in range(E//9+1):
  for x2 in range((E-9*x3)//4+1):
   x1=E-9*x3-4*x2;x0=Q-1-x1-x2-x3
   if x0<0:continue
   x=[x0,x1,x2,x3];B=[]
   for j in range(0,n+1,2):
    z=comb(n,j)+sum(c*K(n,j,(n-4*w)//2)for w,c in enumerate(x))
    if z<0 or z%Q:break
    B.append(z//Q)
   if len(B)==9 and x3 in Bmax and B[2]<=Bmax[x3]:sol.append((sum(x[1:]),x,B[2],Bmax[x3]))
 print('rank',d,'spectra surviving',len(sol),'minimum',min(sol))
 assert min(sol)[0]==({8:86,9:234}[d])
