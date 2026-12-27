# Exact row necessities for repeated-coordinate Gram candidates.
import sympy as sp
from math import isqrt
from itertools import combinations
from pathlib import Path
from functools import lru_cache
import sys,time
def test(line):
 a=line.split();O=int(a[1].split('=')[1]);T=int(a[2].split('=')[1]);W=int(a[3].split('=')[1]);mid=a.index('MI');E=21-O
 c=[];g=[];pat=[];ids={}
 if a[4]=='G':
  end=a.index('SAME');mi=list(map(int,a[mid+1:end]));same=[tuple(map(int,x.split(':')))for x in a[end+1:]]
  for x in a[5:mid]:
   ci,k,id0,*z=map(int,x.split(':'));assert len(z)==E
   if id0>=0:assert k==1;ids[id0]=len(c)
   g.append(list(range(len(c),len(c)+k)));c.extend([ci]*k);pat.extend([z]*k)
 else:
  mi=list(map(int,a[mid+1:]));same=[]
  for x in a[5:mid]:
   ci,z,k=map(int,x.split(':'));g.append(list(range(len(c),len(c)+k)));c.extend([ci]*k);pat.extend([[(z>>j)&1 for j in range(E)]]*k)
 assert len(c)==O;c.extend(mi);g.extend([[O+i]for i in range(E)])
 Z=[[0]*21 for _ in range(21)]
 for i,z in enumerate(pat):
  for j,v in enumerate(z):Z[i][O+j]=Z[O+j][i]=v
 for i,j,v in same:
  i=ids[i]if i<O else i;j=ids[j]if j<O else j;Z[i][j]=Z[j][i]=v
 return solve(O,T,W,c,Z,g)
def solve(O,T,W,c,Z,groups):
 E=21-O
 M=sp.Matrix(21,21,lambda i,j:21-c[i] if i==j else -1+2*Z[i][j] if (i<O)==(j<O) else -2*Z[i][j])
 D=int(M.det(method='domain-ge'));v=None
 if D<0:return 'negativeDet'
 if D==0:
  ns=M.nullspace()
  if len(ns)!=1:return 'rank<20'
  v=ns[0];d=sp.ilcm(*[x.q for x in v]);v=sp.Matrix([int(x*d)for x in v]);M0=M+v*v.T
  if any(M0[:i,:i].det(method='domain-ge')<=0 for i in range(1,22)):return 'notPSD'
  D=int(M0.det(method='domain-ge'));A=M0.inv(method='DM')*D
 else:
  if isqrt(D)**2!=D:return 'nonsquare'
  A=M.inv(method='DM')*D
 assert all(x.q==1 for x in A);A=[[int(A[i,j])for j in range(21)]for i in range(21)]
 # Group members must be freely permutable in M and A.
 for G in groups:
  for i,j in combinations(G,2):
   assert A[i][i]==A[j][j] and all(A[i][k]==A[j][k]for k in range(21)if k not in (i,j))
   if v is not None:assert v[i]==v[j]
 options=[]
 for z,G in enumerate(groups):
  i=G[0];ci=c[i];h=(22-ci-(O if i<O else E))//2+sum(Z[i][j]*(1 if (i<O)==(j<O) else -1)for j in range(21))
  if not ci:
   if abs(h)>T or (T-h)%2:return 'emptyParity'
   options.extend([[(0,0)]]*len(G));continue
  sizes=[len(g)-(j==z)for j,g in enumerate(groups)];di=0
  for j,g in enumerate(groups):
   di+=A[g[0]][g[0]]*sizes[j]
   if len(g)>1:di-=A[g[0]][g[1]]*sizes[j]
  def row(target):
   def dfs(sums,total,val,kernel):
    j=len(sums)
    if j==len(groups):return total==target and (kernel==0 and val<=D if v is not None else val==D)
    rem=sum(sizes[j+1:]);g=groups[j];x=sizes[j];off=A[g[0]][g[1]]if len(g)>1 else 0
    for y in range(-x,x+1,2):
     if abs(target-total-y)>rem:continue
     value=off*y*y+2*y*sum(A[g[0]][groups[l][0]]*u for l,u in enumerate(sums))
     if dfs(sums+[y],total+y,val+value,kernel+(int(v[g[0]])*y if v is not None else 0)):return True
    return False
   return dfs([],0,di,0)
  a0=row(0);a1=row(2);opts=[]
  for a in range(ci+1):
   if ((T-a-h)%2 or abs(h)>T-a or (a and not a1)or (a<ci and not a0)):continue
   z0=ci-2*a;opts.append((a,z0*(z0+1)))
  if not opts:return ('noRow',i,ci,h,a0,a1,'singular' if v is not None else 'full')
  options.extend([opts]*len(G))
 dp={(0,0)}
 for opt in options:dp={(a+b,x+w)for a,x in dp for b,w in opt if a+b<=T and x+w<=W}
 return 'survives' if (T,W)in dp else 'activeSum'
if __name__=='__main__':
 for f in sys.argv[1:]:
  for l in Path(f).read_text().splitlines():
   if l.startswith('MODPASS'):print(l,test(l),flush=True)
