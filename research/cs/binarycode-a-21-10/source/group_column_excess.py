# Exact aggregation of the sparse column-Gram excess for 20 distinct-coordinate
# near pairs and 3 singletons. Depends on exact projection-distance filters.
from pathlib import Path
from itertools import combinations,permutations
from collections import Counter
from math import comb
P=[(10,14,18),(10,16,16),(12,12,18)]
pairs=[(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]
cat=[(i,j) for i in range(4) for j in range(i,4) if not(i==j==3)]

def det(A):
 n=len(A);out=0
 for p in permutations(range(n)):
  sig=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n));term=sig
  for i in range(n):term*=A[i][p[i]]
  out+=term
 return out

def psd(A):
 return all(det([[A[i][j] for j in I] for i in I])>=0 for r in range(1,5) for I in combinations(range(4),r))

for a,b,c in P:
 n11=(a+b-c)//2; sizes=[n11,a-n11,b-n11];assert sum(sizes)==21
 p=Path(f'a21-binary-code/experiments/projection-krawtchouk-survivors-{a}-{b}-{c}.txt');rows={tuple(map(int,l.split())) for l in p.read_text().splitlines()};byL={}
 for r in rows:
  S=290+sum(r[:3])+sum((d-10)//2 for d in [a,b,c]);Q=690+sum(r[:3])+sum(((d-10)//2)**2 for d in [a,b,c]);L=2*Q-S-1155;byL.setdefault(L,set()).add(r)
 surv=set();checks=Counter();cert=[]
 for miss in range(3):
  m=sizes.copy();m[miss]-=1;m.append(1)
  v=[[1,1,1] for _ in range(4)]
  for g in range(3):v[g][g]=-1
  v[3]=[-x for x in v[miss]]
  base=[[0]*4 for _ in range(4)]
  for g in range(3):base[g][g]=m[g]*(21-2*m[g]);base[g][3]=base[3][g]=m[g]*(1 if g==miss else -1)
  base[3][3]=20
  cap=[comb(m[i],2) if i==j else m[i]*m[j] for i,j in cat]
  for L,targets in sorted(byL.items()):
   # Every z=+1 costs1, z=-1 costs3,z=+2 costs6; other integer z cost>7.
   assert L<=7
   def rec(idx,remain,totals,odd):
    if idx==len(cat):
     if remain:return
     checks['aggregate']+=1
     # Missing column has even odd-edge degree.
     if odd[3]%2:return
     A=[r.copy() for r in base]
     for (i,j),z in zip(cat,totals):
      if i==j:A[i][i]+=4*z
      else:A[i][j]+=2*z;A[j][i]+=2*z
     C=[[sum(v[g][i]*A[g][h]*v[h][j] for g in range(4) for h in range(4)) for j in range(3)] for i in range(3)]
     if any(C[i][j]%4 for i,j in pairs):return
     r=tuple(C[i][j]//4 for i,j in pairs)
     if r not in targets:return
     checks['covarianceMatch']+=1
     t=40-sum(r[:3]);p2=[r[j]-20+m[j]+t for j in range(3)]
     if any(x%2 or x<0 or x>2*m[j] for j,x in enumerate(p2)):return
     p=[x//2 for x in p2]
     if any(p[j]>odd[j] or (p[j]-odd[j])%2 for j in range(3)):return
     checks['degreeMatch']+=1
     if not psd(A):return
     checks['psd']+=1;surv.add(r);cert.append((miss,L,r,tuple(totals),tuple(odd)))
     return
    i,j=cat[idx]
    for n2 in range(min(cap[idx],remain//6)+1):
     left=remain-6*n2
     for nm in range(min(cap[idx]-n2,left//3)+1):
      for np in range(min(cap[idx]-n2-nm,left-3*nm)+1):
       no=odd.copy();no[i]+=np+nm;no[j]+=np+nm
       rec(idx+1,left-3*nm-np,totals+[np-nm+2*n2],no)
   rec(0,L,[],[0]*4)
 print((a,b,c),'initial',len(rows),'survivingCovariances',len(surv),'checks',dict(checks),'certs',len(cert),flush=True)
 Path(f'a21-binary-code/experiments/group-excess-survivors-{a}-{b}-{c}.txt').write_text(''.join(str(c)+'\n' for c in cert))
