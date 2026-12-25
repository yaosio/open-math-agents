"""All loopless simple literal digraphs with positive in/out degree and excess one.
Suppress (1,1) paths to figure-eight, theta, or directed barbell core.
"""
from collections import Counter
import sys
def ps(n,k=2):
 if n==0:yield ()
 for a in range(k,n+1):
  for p in ps(n-a,a):yield (a,)+p
def skeletons(n):
 A=[]
 for a in range(2,n+1):
  for b in range(a,n+1):
   for p in ps(n-(a+b-1)) if n>=a+b-1 else []:A.append(('figure',(a,b),p))
 for a in range(1,n+1):
  for b in range(a,n+1):
   if a==b==1:continue
   for c in range(1,n+1):
    for p in ps(n-(a+b+c-1)) if n>=a+b+c-1 else []:A.append(('theta',(a,b,c),p))
 for a in range(2,n+1):
  for b in range(1,n+1):
   for c in range(2,n+1):
    for p in ps(n-(a+b+c-1)) if n>=a+b+c-1 else []:A.append(('barbell',(a,b,c),p))
 return A
def build(n,T):
 kind,lengths,cycles=T;E=[];gens=[];nextv=1 if kind=='figure' else 2
 def path(x,y,l):
  nonlocal nextv
  inner=list(range(nextv,nextv+l-1));nextv+=l-1
  seq=[x]+inner+[y];E.extend(zip(seq,seq[1:]));return inner
 def swap(a,b):
  g=list(range(n));assert len(a)==len(b)
  for x,y in zip(a,b):g[x],g[y]=g[y],g[x]
  gens.append(g)
 if kind=='figure':
  a,b=lengths;X=path(0,0,a);Y=path(0,0,b)
  if a==b:swap(X,Y)
 elif kind=='theta':
  a,b,c=lengths;X=path(0,1,a);Y=path(0,1,b);path(1,0,c)
  if a==b:swap(X,Y)
 else:
  a,b,c=lengths;path(0,0,a);path(0,1,b);path(1,1,c)
 prev=None
 for l in cycles:
  C=list(range(nextv,nextv+l));nextv+=l;E.extend((C[i],C[(i+1)%l])for i in range(l))
  for r in range(1,l):
   g=list(range(n))
   for i,j in zip(C,C[r:]+C[:r]):g[i]=j
   gens.append(g)
  if prev is not None and len(prev)==l:swap(prev,C)
  prev=C
 assert nextv==n and len(E)==len(set(E))==n+1
 assert all(a!=b for a,b in E)
 assert all(Counter(a for a,b in E)[i]>=1 and Counter(b for a,b in E)[i]>=1 for i in range(n))
 es=set(E);assert all(es=={(g[a],g[b])for a,b in E}for g in gens)
 return E,gens
if __name__=='__main__':
 n=int(sys.argv[1]);A=skeletons(2*n)
 with open(sys.argv[2],'w')as f:
  print(n,len(A),file=f)
  for k,T in enumerate(A):
   E,G=build(2*n,T);print(len(E),len(G),file=f)
   for a,b in E:print(a,b,file=f)
   for g in G:print(*g,file=f)
 print(n,len(A),Counter(x[0]for x in A))
