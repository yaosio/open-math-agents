"""Extract the exact discrepancy box of a known optimal word. Extend
its directed metric to one more symbol, but DO NOT preserve the old
word or order of old edges. Near-ordered boxes yield tiny graphs.
"""
import metric_box as M, ordered_tokens as O
from itertools import product
from collections import Counter
import json,sys,time

def extract(f,n):
 w=json.load(open(f));k=max(w)+1;i=next(i for i in range(len(w))if all(w[(i+j)%len(w)]==0 for j in range(n)));w=w[i:]+w[:i];c=[0]*k;d=[[0]*k for _ in range(k)]
 for a in w:
  c[a]+=1
  for i in range(k):
   for j in range(k):d[i][j]=max(d[i][j],c[j]-c[i])
 assert all(d[i][j]+d[j][i]==n for i in range(k)for j in range(i+1,k))
 assert all(d[i][k0]<=d[i][j]+d[j][k0]for i in range(k)for j in range(k)for k0 in range(k))
 return d

def extend(d,n):
 k=len(d);A=[]
 for a in product(range(n+1),repeat=k-1):
  a=(0,)+a
  if any(d[i][j]>a[i]+n-a[j]or a[i]>d[i][j]+a[j]or n-a[j]>n-a[i]+d[i][j]for i in range(k)for j in range(k)):continue
  D=[r+[a[i]]for i,r in enumerate(d)]+[[n-x for x in a]+[0]]
  assert all(D[i][j]+D[j][i]==n for i in range(k+1)for j in range(i+1,k+1));assert all(D[i][l]<=D[i][j]+D[j][l]for i in range(k+1)for j in range(k+1)for l in range(k+1));A.append((a,D))
 return A

def states(d,n):
 k=len(d);c=0
 def rec(x):
  nonlocal c
  i=len(x)
  if i==k:c+=1;return
  for b in range(n+1):
   if all(-d[j][i]<=b-a<=n-d[j][i]for j,a in enumerate(x)):rec(x+[b])
 rec([0]);return c

if __name__=='__main__':
 f=sys.argv[1];n=int(sys.argv[2]);d=extract(f,n);A=extend(d,n);S=sorted((states(D,n),a,D)for a,D in A);print('valid directed-metric extensions',len(S),'states distribution',Counter(s for s,a,D in S),flush=True)
 idx=int(sys.argv[3]);s,a,D=S[idx];print('extension',idx,a,'states',s,'matrix',D,flush=True);M.D=D;O.arcs=M.box_arcs;O.solve(len(D),n,float(sys.argv[4]),True)
