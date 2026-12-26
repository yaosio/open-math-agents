"""Reconstruct the repeated depth pattern observed in n4 and n6 core cycles.
Only forced edges are assigned initially; all other ICR orbits remain optional."""
import itertools,json,sys
def calc(n):
 k=4;m=k**(n-1);L=k**n
 F=lambda s:s%m*k+(s//m+1)%k
 FI=lambda t:((t%k-1)%k)*m+t//k
 def orbit(s):
  a=s;q=[]
  while True:
   q.append(s);s=F(s)
   if s==a:return q
 def allowed(s,d):
  a=[];z=s
  for _ in range(n):a.append(z%k);z//=k
  return not(len(set(a))==1 and d==a[0])and not(set(a)|{d}<={0,1})and not(set(a)|{d}<={1,2})
 seeds=[0,4,8,12]
 cyc=[orbit(s)for s in seeds]
 assert len(set(s for q in cyc for s in q))==sum(map(len,cyc))
 depth={}
 for g,q in enumerate(cyc):
  for r,s in enumerate(q):
   if g==0:d=3 if r<2*n-1 or r==4*n-1 else 0 if r<3*n-1 else 2
   elif g==1:d=3 if r<n-1 or r>=3*n-1 else 0 if r<2*n-1 else 2
   elif g==2:d=0 if r<n-1 or r==4*n-1 else 2 if r<2*n-1 else 3
   else:d=2 if r<n-1 or r==4*n-1 else 3 if r<3*n-1 else 0
   assert allowed(s,d),(n,g,r,d)
   depth[s]=d
 p={};inv={}
 def setdepth(s,d):
  if s in depth:
   assert depth[s]==d,(n,s,depth[s],d)
   return
  for t in orbit(s):
   assert t not in depth and allowed(t,d),(n,s,t,d)
   depth[t]=d
 def edge(s,t):
  assert p.get(s,t)==t and inv.get(t,s)==s,(n,s,t,p.get(s),inv.get(t))
  p[s]=t;inv[t]=s
  if t!=F(s):
   assert depth[s]==t%k
   setdepth(t,(s//m+1)%k)
  else:setdepth(t,depth[s])
 for s in list(depth):
  t=F(s)
  if depth[t]!=depth[s]:
   b=depth[s];t=s%m*k+b
   edge(s,t)
 for t in list(depth):
  v=FI(t)
  if depth[v]!=depth[t]:
   u=((depth[t]-1)%k)*m+v%m
   setdepth(u,t%k);edge(u,t)
 # other possible switches only between same-tail states with verified depth relation
 rem=set(depth);O=[]
 while rem:
  s=min(rem);q=orbit(s)
  for v in q:rem.remove(v)
  O.append(q)
 print(n,'forced',len(p),'orbits',len(O),'cycles',[(min(q),set(depth[s]for s in q))for q in O],flush=True)
 return depth,p,inv
if __name__=='__main__':
 for n in range(4,30):calc(n)
