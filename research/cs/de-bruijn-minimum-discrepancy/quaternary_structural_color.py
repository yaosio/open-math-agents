"""Construct fixed color law from unique one-marker reps and a periodic 3-class spine.
The proposed spine uses four single-coordinate changes and only three new orbits per weight.
Boundary exceptional cases are audited separately."""
from quaternary_spine import *
from quaternary_seven_core import seven_core
import sys
pat=[[(2,0,0),(2,1,0),(2,1,1)],[(1,3,0),(3,3,0),(3,3,1)],[(1,3,0),(1,3,1),(3,3,1)]]
pc=[(2,1,0),(0,2,1),(0,3,1)]
def spine(n):
 d={}
 for w in range(3,n-3):
  a=(1,)*w+(0,)*(n-w)
  for t,c in zip(pat[w%3],pc[w%3]):
   b=list(a)
   for j,k in zip((0,w,w+1),t):b[j]=k
   b=tuple(b);key=canon(b)
   assert free(b)and key not in core(n)
   assert key not in d or d[key]==c
   assert marker_color(b) in (None,c), (n,w,b,c,marker_color(b))
   d[key]=c
 return d
def mark_all(a):
 # include all right marker words with or without a binary 1, after checking free.
 reps=[w for w in orbit(a) if w[-1]==0 and w.count(2)==1 and w.count(3)==0 and w.index(2)>0]
 if reps:
  w=min(reps);return 2-w[w.index(2)-1]
 return None
def color(a,n,sp):
 dd=canon(a)
 if dd in sp:return sp[dd]
 if not free(a):return 3
 x=mark_all(a)
 if x is not None:return x
 return (2*dd.count(3)-sum(x==y==3 for x,y in zip(dd,dd[1:]+dd[:1])))%4
def audit(n):
 m=4**(n-1);M=4*m;F=lambda s:s%m*4+(s//m+1)%4
 oid=[-1]*M;O=[];C=[];force=[];sp=spine(n)
 for s in range(M):
  if oid[s]>=0:continue
  q=[];u=s
  while oid[u]<0:oid[u]=len(O);q.append(u);u=F(u)
  O.append(q);a=tuple((s//4**(n-1-i))%4 for i in range(n))
  force.append(not free(a));C.append(color(a,n,sp))
 d,p,_=seven_core(n);co={oid[s]for s in d};seen=set(co);Q=[];P={}
 for u,du in d.items():
  if p[u]!=F(u):continue
  v=(du-1)%4*m+u%m;j=oid[v]
  if j not in seen and C[j]==(u//m+1)%4:
   Q.append(j);seen.add(j);P[j]=(-1,u,v)
 for i in Q:
  for u in O[i][:n]:
   for e in (1,2,3):
    v=(u//m+e)%4*m+u%m;j=oid[v]
    if j not in seen and (C[i]-C[j])%4==e:
     Q.append(j);seen.add(j);P[j]=(i,u,v)
 bad=[]
 for b in __import__('itertools').product((0,1),repeat=n-1):
  if not any(b):continue
  s=sum(x*4**(n-1-i)for i,x in enumerate(b));i=oid[s]
  if i not in seen:bad.append(''.join(map(str,b+(0,))))
 print(n,'forced missing',len(bad),'weights',Counter(x.count('1')for x in bad),'examples',bad[:8],flush=True)
 # test each canonical weight reached, print paths for boundary seeds
 for w in [1,2,3,n-3,n-2,n-1]:
  if not 0<w<n:continue
  a=(1,)*w+(0,)*(n-w);s=sum(x*4**(n-1-i)for i,x in enumerate(a));i=oid[s];path=[]
  while i in P:
   aa=tuple((O[i][0]//4**(n-1-j))%4 for j in range(n))
   path.append(''.join(map(str,canon(aa)))+':'+str(C[i]));i=P[i][0]
  print('  w',w,' -> '.join(path), 'core' if oid[s] in co else '',flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]or ['7','8','9','10']):audit(n)
