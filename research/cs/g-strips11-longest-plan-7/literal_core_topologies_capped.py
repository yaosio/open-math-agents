"""Enumerate low-surplus directed literal skeletons by compressing degree-(1,1) paths.
Each graph is loopless simple before suppression; core may have parallel/self arcs.
"""
from collections import Counter
from itertools import permutations
import sys,time
def partitions(n,k=2):
 if n==0:yield ()
 for a in range(k,n+1):
  for p in partitions(n-a,a):yield (a,)+p
def comps(n,r,lo=1):
 if r==1:
  if n>=lo:yield (n,)
  return
 for x in range(lo,n-lo*(r-1)+1):
  for a in comps(n-x,r-1,lo):yield (x,)+a
def core_matrices(k,r):
 m=r+k;perms=list(permutations(range(r)));seen=set()
 def canon(M):
  return min(tuple(M[p[i]*r+p[j]]for i in range(r)for j in range(r))for p in perms)
 for out in comps(m,r):
  for inc in comps(m,r):
   if any(a==b==1 for a,b in zip(out,inc)):continue
   # degree-pair sequence can be ordered canonically, reducing row/column assignments.
   if list(zip(out,inc))!=sorted(zip(out,inc)):continue
   def rec(i,rem,M):
    if i==r:
     q=canon(M)
     if q not in seen:seen.add(q);yield q
     return
    for row in comps(out[i],r,0):
     if all(a<=b for a,b in zip(row,rem)):yield from rec(i+1,tuple(b-a for a,b in zip(row,rem)),M+row)
   yield from rec(0,inc,())
def core_edge_groups(M,r):
 return [(i,j,M[i*r+j])for i in range(r)for j in range(r)if M[i*r+j]]
def lengths_for_group(a,b,m,limit):
 # nondecreasing lengths for parallel paths, >=2 for loops, at most one length1 otherwise.
 def rec(left,last,remaining):
  if left==0:yield ();return
  for x in range(last,remaining//left+1):
   for z in rec(left-1,max(x,2),remaining-x):yield (x,)+z
 yield from rec(m,2+(a!=b)*(-1),limit)
def topologies(N,k,maxr=None):
 for r in range(1,min(2*k,N,maxr if maxr is not None else N)+1):
  for M in core_matrices(k,r):
   groups=core_edge_groups(M,r);ids={(a,b):i for i,(a,b,_)in enumerate(groups)}
   autos=[p for p in permutations(range(r)) if all(M[i*r+j]==M[p[i]*r+p[j]]for i in range(r)for j in range(r))]
   def rec(i,rem,L):
    if i==len(groups):
     for p in autos:
      q=tuple(L[ids[p[a],p[b]]]for a,b,m in groups)
      if q<L:return
     for C in partitions(rem):yield (r,groups,L,C,autos)
     return
    a,b,m=groups[i];reserve=sum((2*x if u==v else 2*x-1)for u,v,x in groups[i+1:])
    # expanded vertices = r + sum(l-1), so total path lengths <= rem + number of edges.
    limit=rem+m-max(0,reserve-sum(x for _,_,x in groups[i+1:]))
    for z in lengths_for_group(a,b,m,limit):
     used=sum(z)-m
     if used<=rem:yield from rec(i+1,rem-used,L+(z,))
   yield from rec(0,N-r,())
def build(N,T):
 r,groups,L,C,autos=T;E=[];gens=[];at=r;paths={};ids={(a,b):i for i,(a,b,_)in enumerate(groups)}
 for i,(a,b,m) in enumerate(groups):
  for j,l in enumerate(L[i]):
   seq=[a]+list(range(at,at+l-1))+[b];at+=l-1;E.extend(zip(seq,seq[1:]));paths[i,j]=seq[1:-1]
 def swap(a,b):
  g=list(range(N));assert len(a)==len(b)
  for x,y in zip(a,b):g[x],g[y]=g[y],g[x]
  gens.append(g)
 for i,(a,b,m) in enumerate(groups):
  for j in range(m-1):
   if L[i][j]==L[i][j+1]:swap(paths[i,j],paths[i,j+1])
 for p in autos:
  if tuple(p)==tuple(range(r)):continue
  if any(L[i]!=L[ids[p[a],p[b]]]for i,(a,b,m) in enumerate(groups)):continue
  g=list(range(N));g[:r]=p
  for i,(a,b,m) in enumerate(groups):
   t=ids[p[a],p[b]]
   for j in range(m):
    for x,y in zip(paths[i,j],paths[t,j]):g[x]=y
  gens.append(g)
 prev=None
 for l in C:
  D=list(range(at,at+l));at+=l;E.extend((D[i],D[(i+1)%l])for i in range(l))
  for t in range(1,l):
   g=list(range(N))
   for x,y in zip(D,D[t:]+D[:t]):g[x]=y
   gens.append(g)
  if prev is not None and len(prev)==l:swap(prev,D)
  prev=D
 assert at==N and len(E)==len(set(E))
 es=set(E); assert all(a!=b for a,b in E) and all(es=={(g[a],g[b])for a,b in E}for g in gens)
 return E,gens
if __name__=='__main__':
 n=int(sys.argv[1]);k=int(sys.argv[2]);s=time.monotonic();stats=Counter();A=[]
 for T in topologies(2*n,k):stats[T[0]]+=1;A.append(T)
 print('n',n,'excess',k,'topologies',len(A),'core-size distribution',dict(stats),'seconds',time.monotonic()-s,flush=True)
 if len(sys.argv)>3:
  with open(sys.argv[3],'w')as f:
   print(n,len(A),file=f)
   for T in A:
    E,G=build(2*n,T);print(len(E),len(G),file=f)
    for a,b in E:print(a,b,file=f)
    for g in G:print(*g,file=f)
