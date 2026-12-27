# Stronger exact two-row compatibility in full-rank repeated Gram candidates.
from math import isqrt
from itertools import product,combinations
from functools import lru_cache
from pathlib import Path
import sympy as sp
import sys,time
def parse(line):
 a=line.split();O=int(a[1].split('=')[1]);T=int(a[2].split('=')[1]);W=int(a[3].split('=')[1]);mid=a.index('MI');E=21-O
 c=[];g=[];pat=[];ids={}
 if a[4]=='G':
  end=a.index('SAME');mi=list(map(int,a[mid+1:end]));same=[tuple(map(int,x.split(':')))for x in a[end+1:]]
  for x in a[5:mid]:
   ci,k,id0,*z=map(int,x.split(':'));assert len(z)==E
   if id0>=0:ids[id0]=len(c)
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
 return O,T,W,c,Z,g
def solve(line):
 O,T,W,c,Z,G=parse(line);E=21-O
 M=sp.Matrix(21,21,lambda i,j:21-c[i] if i==j else -1+2*Z[i][j] if (i<O)==(j<O) else -2*Z[i][j])
 D=int(M.det(method='domain-ge'))
 if D<=0:return 'rank-not-full'
 if isqrt(D)**2!=D:return 'nonsquare'
 A=M.inv(method='DM')*D;A=[[int(A[i,j])for j in range(21)]for i in range(21)]
 n=len(G);gi={i:j for j,g in enumerate(G)for i in g};C=[[A[g[0]][h[0]]for h in G]for g in G];diag=[]
 for k,g in enumerate(G):
  off=A[g[0]][g[1]] if len(g)>1 else 0;diag.append(A[g[0]][g[0]]-off);C[k][k]=off
 @lru_cache(None)
 def profiles(group,t):
  sizes=[len(g)-(k==group)for k,g in enumerate(G)];base=sum(a*b for a,b in zip(diag,sizes));out=[]
  def dfs(row,total,val):
   k=len(row)
   if k==n:
    if total==t and val==D:out.append(tuple(row))
    return
   rem=sum(sizes[k+1:])
   for z in range(-sizes[k],sizes[k]+1,2):
    if abs(t-total-z)>rem:continue
    dfs(row+[z],total+z,val+C[k][k]*z*z+2*z*sum(C[k][j]*row[j]for j in range(k)))
  dfs([],0,base);return out
 def groupdots(k,i,j,u,v):
  g=G[k];a=(i in g);b=(j in g);m=len(g)-a-b+(i==j and a)
  # On the common nonzero coordinates, first loses its sign at j if j!=i; same vice versa.
  uu=[u-z for z in (-1,1)] if b and i!=j else [u]
  vv=[v-z for z in (-1,1)] if a and i!=j else [v]
  out=set()
  for x,y in product(uu,vv):
   if abs(x)>m or abs(y)>m or (x+m)%2 or (y+m)%2:continue
   p=(m+x)//2;q=(m+y)//2
   for z in range(max(0,p+q-m),min(p,q)+1):out.add(m-2*(p+q-2*z))
  return sorted(out)
 @lru_cache(None)
 def pair(i,j,s,t):
  dtargets=(0,) if i==j and s==t else (-2,2) if i==j else (-1,1)
  for u,v in product(profiles(gi[i],s),profiles(gi[j],t)):
   base=sum(C[k][l]*u[k]*v[l]for k in range(n)for l in range(n))
   opts=[groupdots(k,i,j,u[k],v[k])for k in range(n)]
   if any(not x for x in opts):continue
   # exact DP of dot and weighted dot, small because equal diagonal coefficients
   states={(0,0)}
   for k,o in enumerate(opts):states={(a+b,x+diag[k]*b)for a,x in states for b in o}
   if any((d,-base)in states for d in dtargets):return True
  return False
 # Enumerate all occupancy active assignments, enforcing per-pair conditions
 # between rows already assigned. Regular twin columns same parity fixes a.
 opts=[]
 for i,ci in enumerate(c):
  h=(22-ci-(O if i<O else E))//2+sum(Z[i][j]*(1 if (i<O)==(j<O) else -1)for j in range(21))
  opt=[]
  for a in range(ci+1):
   if (T-a-h)%2 or abs(h)>T-a:continue
   if a and not profiles(gi[i],2):continue
   if a<ci and not profiles(gi[i],0):continue
   if a>=2 and not pair(i,i,2,2):continue
   if ci-a>=2 and not pair(i,i,0,0):continue
   if a and a<ci and not pair(i,i,0,2):continue
   v=ci-2*a;opt.append((a,v*(v+1)))
  if not opt:return ('same-group pair impossible',i,ci)
  opts.append(opt)
 order=sorted(range(21),key=lambda i:len(opts[i]));chosen={};nodes=0
 def dfs(k,A0,W0):
  nonlocal nodes
  nodes+=1
  if A0>T or W0>W:return False
  if k==len(order):return A0==T and W0==W
  i=order[k]
  for a,w in opts[i]:
   statuses=([0]if a<c[i]else[])+([2]if a else[])
   if any(not pair(i,j,s,t)for j,b in chosen.items()for s in statuses for t in (([0]if b<c[j]else[])+([2]if b else[]))):continue
   chosen[i]=a
   if dfs(k+1,A0+a,W0+w):return True
   chosen.pop(i)
  return False
 return ('survives pair check',nodes)if dfs(0,0,0)else ('no compatible pair assignment',nodes)
if __name__=='__main__':
 for f in sys.argv[1:]:
  for l in Path(f).read_text().splitlines():
   if not l.startswith('MODPASS') or not l.endswith('survives'):continue
   L=l.rsplit(' ',1)[0];st=time.time();print(L,solve(L),'sec',round(time.time()-st,3),flush=True)
