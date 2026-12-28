"""Construct the same signed graph by exact per-carrier angular order."""
from signed_colour import *
from functools import cmp_to_key
from math import comb

def ordered_graph(z):
 n=len(z);P=list(I.combinations(range(n),2));ids={p:i for i,p in enumerate(P)}
 points=[cross(z[i],z[j]) for i,j in P];assert all(any(p) for p in points);E=[]
 for i,zi in enumerate(z):
  u=next(u for a in [(1,0,0),(0,1,0),(0,0,1)] if any(u:=cross(zi,a)));v=cross(zi,u)
  items=[]
  for j in range(n):
   if i==j:continue
   q=ids[tuple(sorted((i,j)))];px=dot(u,points[q]);py=dot(v,points[q]);assert px or py
   flip=(py<0 or (py==0 and px<0));items.append(((-px if flip else px),(-py if flip else py),q,int(flip)))
  def cmp(a,b):
   d=a[0]*b[1]-a[1]*b[0];assert d or a[2]==b[2], 'triple intersection'
   return -1 if d>0 else (1 if d<0 else 0)
  items.sort(key=cmp_to_key(cmp))
  for t in range(len(items)):
   a,b=items[t],items[(t+1)%len(items)];q,r=sorted((a[2],b[2]));E.append((q,r,a[3]^b[3]^(t==len(items)-1)))
 assert len(E)==2*comb(n,2)
 return P,sorted(E)

def gen(k,rng):
 # A moment curve guarantees all triples independent and provides large, exact integers.
 xs=rng.sample(range(-1000000,1000000),k)
 # Each coordinate form is a polynomial of degree <=2; nonsingular basis.
 return [(1,x,x*x) for x in xs]
if __name__=='__main__':
 rng=random.Random(96613)
 for k in (10,20,40,80,160,320):
  z=gen(k,rng)
  t=time.perf_counter();P,E=signed_graph(z);a=time.perf_counter()-t
  t=time.perf_counter();Q,F=ordered_graph(z);b=time.perf_counter()-t
  assert P==Q and sorted(E)==F
  print(k,len(P),len(E),f'{a:.6f}s',f'{b:.6f}s',f'{a/b:.2f}x',flush=True)
