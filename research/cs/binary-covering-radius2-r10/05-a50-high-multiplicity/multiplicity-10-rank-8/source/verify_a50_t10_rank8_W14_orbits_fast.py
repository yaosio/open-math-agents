from itertools import permutations
from math import factorial,comb
from collections import Counter
from pathlib import Path
import numpy as np
it=iter(map(int,Path('a50-t10-rank8-twosided-max-options.in').read_text().split()));R=next(it);O=[]
for r in range(R):
 g=next(it);M=tuple(next(it)for _ in range(8));V={}
 for k in range(11):
  for ga in (0,1):V[k,ga]=[tuple(next(it)for _ in range(8))for _ in range(next(it))]
 O.append((g,M,V))
for root,h in [(29,0),(20,1),(25,1)]:
 G,M,V=O[root];j=1 if h else(2 if M[2]<=M[3]else 3);K=M[j];assert K==2
 for l in open(f'a50-t10-rank8-W14-{"U1-"if h else ""}r{root}-orbits.log'):
  a=l.split();w,c1,c2=int(a[3]),int(a[5]),int(a[7]);z=10-w;rel=((1<<w)-1)<<z;gamma=((1<<c1)-1)|(((1<<c2)-1)<<z);sizes=[c1,z-c1,c2,w-c2]
  X=[0];B=[]
  for x in range(1,512):
   if (x&rel).bit_count()%2==0 and x not in X:B.append(x);X+=[x^y for y in X]
  coord=lambda m:sum(((m&b).bit_count()%2)<<i for i,b in enumerate(B))
  D={coord(1<<i)for i in range(10)};rep={coord(m):m for m in range(1024)if m.bit_count()%2==1-h};assert len(rep)==256
  allowed=[{v[j]for v in V[x.bit_count(),(x&gamma).bit_count()%2]}for x in X];order=sorted(range(1,256),key=lambda i:len(allowed[i]));L=set();tot=0
  def sig(cols):
   r=[];q=0
   for n in sizes:r.append(tuple(sorted(cols[q:q+n])));q+=n
   return tuple(r)

  def canon_stab(p):
   cols=[sum(((rep[v]>>i)&1)<<j for j,v in enumerate(p))for i in range(10)]
   S=sig(cols);out=[];stab=0;prod0=1
   for block in S:
    for count in Counter(block).values():prod0*=factorial(count)
   for perm in [(0,1),(1,0)]:
    c=[sum(((a>>i)&1)<<j for j,i in enumerate(perm))for a in cols]
    for u in range(4):
     v=sig(c[:z]+[x^u for x in c[z:]]);out.append(v)
     if v==S:stab+=prod0
   if p[0]==p[1]:stab//=2
   return min(out),stab
  gp=1
  for n in sizes:gp*=factorial(n)
  for line in open(f'a50-t10-rank8-W14-{"U1-"if h else ""}r{root}-w{w}-a{c1}-b{c2}.out'):
   p,q,n=map(int,line.split());assert all(2-2*((p&i).bit_count()%2+(q&i).bit_count()%2)in allowed[i]for i in order)
   c,stab=canon_stab((p,q));assert c not in L and gp==stab*n;L.add(c);tot+=n
  P=np.array([x for x in range(256)if (x!=0 if h else x not in D)],dtype=int)
  x,y=np.triu_indices(len(P),k=0 if h else 1);P0=P[x];P1=P[y]
  par=np.array([i.bit_count()%2 for i in range(256)])
  ok=np.ones(len(x),bool)
  for i in order:
   v=2-2*(par[P0&i]+par[P1&i]);ok&=np.isin(v,list(allowed[i]))
  assert int(ok.sum())==tot
  print('PASS',root,w,c1,c2,len(L),tot,flush=True)
