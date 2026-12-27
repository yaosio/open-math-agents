# Exact aggregate covariance of row group sums. This is a necessary condition
# stronger than individual row norms and pair feasibility, but not sufficient.
from t21_repeat_pair_compat import parse
from math import isqrt
from itertools import combinations_with_replacement
from functools import lru_cache
from pathlib import Path
import sympy as sp
import sys,time
def solve(line):
 O,T,W,c,Z,G=parse(line);E=21-O
 M=sp.Matrix(21,21,lambda i,j:21-c[i] if i==j else -1+2*Z[i][j] if (i<O)==(j<O) else -2*Z[i][j])
 D=int(M.det(method='domain-ge'))
 if D<=0:return 'rank-not-full'
 if isqrt(D)**2!=D:return 'nonsquare'
 A=M.inv(method='DM')*D;A=[[int(A[i,j])for j in range(21)]for i in range(21)]
 n=len(G);C=[[A[g[0]][h[0]]for h in G]for g in G];diag=[]
 for k,g in enumerate(G):
  off=A[g[0]][g[1]] if len(g)>1 else 0;diag.append(A[g[0]][g[0]]-off);C[k][k]=off
 pairs=[(i,i)for i in range(n)]+[(i,j)for i in range(n)for j in range(i+1,n)]
 target=tuple(sum(int(M[a,b])for a in G[i]for b in G[j])for i,j in pairs)
 H=[(22-c[i]-(O if i<O else E))//2+sum(Z[i][j]*(1 if (i<O)==(j<O) else -1)for j in range(21))for i in range(21)]
 ht=tuple(sum(H[i]for i in g)for g in G)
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
 @lru_cache(None)
 def multiset(group,t,count):
  if not count:return {((0,)*len(pairs),(0,)*n)}
  ps=profiles(group,t);q=[tuple(x[i]*x[j]for i,j in pairs)for x in ps]
  out=set()
  def dfs(at,left,v,h):
   if any(v[i]>target[i]for i in range(n)):return
   if at==len(ps):
    if not left:out.add((v,h))
    return
   for k in range(left+1):
    dfs(at+1,left-k,tuple(a+k*b for a,b in zip(v,q[at])),tuple(a+k*b for a,b in zip(h,ps[at]))if t else h)
  dfs(0,count,(0,)*len(pairs),(0,)*n);return out
 choices=[]
 for k,g in enumerate(G):
  ci=c[g[0]];h=H[g[0]];ops=[]
  for a in range(ci+1):
   if (T-a-h)%2 or abs(h)>T-a:continue
   if a and not profiles(k,2):continue
   if ci-a and not profiles(k,0):continue
   z=ci-2*a;ops.append((a,z*(z+1)))
  aq={(0,0)}
  for _ in g:aq={(a+b,x+w)for a,x in aq for b,w in ops if a+b<=T and x+w<=W}
  opt=set()
  for a,w in aq:
   for (v,h),(u,_) in __import__('itertools').product(multiset(k,2,a),multiset(k,0,ci*len(g)-a)):
    z=tuple(x+y for x,y in zip(v,u))
    if all(z[i]<=target[i]for i in range(n)):opt.add((a,w,z,h))
  choices.append(opt)
 order=sorted(range(n),key=lambda i:len(choices[i]));nodes=0
 def dfs(k,a,w,v,h):
  nonlocal nodes
  nodes+=1
  if a>T or w>W or any(v[i]>target[i]for i in range(n)):return False
  if k==n:return a==T and w==W and v==target and h==ht
  for a0,w0,v0,h0 in choices[order[k]]:
   if dfs(k+1,a+a0,w+w0,tuple(x+y for x,y in zip(v,v0)),tuple(x+y for x,y in zip(h,h0))):return True
  return False
 ok=dfs(0,0,0,(0,)*len(pairs),(0,)*n)
 return ('survives covariance' if ok else 'no covariance',list(map(len,choices)),nodes)
if __name__=='__main__':
 for f in sys.argv[1:]:
  for l in Path(f).read_text().splitlines():
   if not l.startswith('MODPASS') or not l.endswith('survives'):continue
   L=l.rsplit(' ',1)[0];st=time.time();print(L,solve(L),'sec',round(time.time()-st,3),flush=True)
