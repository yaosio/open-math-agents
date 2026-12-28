# Exact compatibility in triangular hull with at most k missing spokes
# at some matched hull vertex. XP algorithm for fixed k, no SAT required.
from fractions import Fraction
from functools import cmp_to_key,lru_cache
from itertools import combinations,permutations
from compat_sat import gp,geom,orient,cross,independent_check

def edge(a,b):return tuple(sorted((a,b)))
def area(P,poly):
 return sum(P[a][0]*P[b][1]-P[a][1]*P[b][0] for a,b in zip(poly,poly[1:]+poly[:1]))
def inside(P,poly,x):
 # Strict winding number, exact rational predicates.
 w=0
 for a,b in zip(poly,poly[1:]+poly[:1]):
  u,v=P[a],P[b];z=orient(u,v,x)
  if z==0 and min(u[0],v[0])<=x[0]<=max(u[0],v[0]) and min(u[1],v[1])<=x[1]<=max(u[1],v[1]):return False
  if u[1]<=x[1]<v[1] and z>0:w+=1
  if v[1]<=x[1]<u[1] and z<0:w-=1
 return w!=0
def diagonal(P,poly,a,b):
 if a==b:return False
 if edge(a,b) in {edge(x,y) for x,y in zip(poly,poly[1:]+poly[:1])}:return True
 if any(cross(P,(a,b),(x,y)) for x,y in zip(poly,poly[1:]+poly[:1])):return False
 mid=(Fraction(P[a][0]+P[b][0],2),Fraction(P[a][1]+P[b][1],2))
 return inside(P,poly,mid)
def polygon_dp(P,Q,poly):
 # Q is already indexed by the same vertex labels as P.
 n=len(poly);D=[[None]*n for _ in poly]
 for i in range(n-1):D[i][i+1]=frozenset({edge(poly[i],poly[i+1])})
 psgn=area(P,poly)>0;qsgn=area(Q,poly)>0
 for l in range(2,n):
  for i in range(n-l):
   j=i+l;a,b=poly[i],poly[j]
   if not(diagonal(P,poly,a,b) and diagonal(Q,poly,a,b)):continue
   for k in range(i+1,j):
    c=poly[k]
    if D[i][k] is None or D[k][j] is None:continue
    if (orient(P[a],P[c],P[b])>0)!=psgn or (orient(Q[a],Q[c],Q[b])>0)!=qsgn:continue
    D[i][j]=D[i][k]|D[k][j]|{edge(a,b)};break
 return D[0][-1]
def split_with_interior(P,Q,poly,I):
 if not I:return polygon_dp(P,Q,poly)
 n=len(poly)
 # Some interior p in any triangulation is on a face with two boundary
 # vertices (shortest dual path from a boundary face to an interior face).
 for p in I:
  for i,j in combinations(range(n),2):
   a,b=poly[i],poly[j]
   # Each segment from boundary to interior, absent proper crossings,
   # lies inside the simple polygon.
   if any(cross(X,(p,v),(e,f)) for X in (P,Q) for v in (a,b)
          for e,f in zip(poly,poly[1:]+poly[:1])):continue
   L=poly[i:j+1]+(p,);R=poly[j:]+poly[:i+1]+(p,)
   # valid cuts must have nonzero areas and partition the other interiors
   if not all(area(X,Z) for X in (P,Q) for Z in (L,R)):continue
   J=tuple(x for x in I if x!=p and inside(P,L,P[x]))
   J2=tuple(x for x in I if x!=p and inside(Q,L,Q[x]))
   if J!=J2:continue
   K=tuple(x for x in I if x!=p and x not in J)
   if not all(inside(X,R,X[x]) for X in (P,Q) for x in K):continue
   s=split_with_interior(P,Q,L,J)
   if s is None:continue
   t=split_with_interior(P,Q,R,K)
   if t is not None:return s|t
 return None
def path(P,a,miss):
 return [(a+1)%3]+sorted([x for x in range(3,len(P)) if x not in miss],
 key=cmp_to_key(lambda x,y:-1 if orient(P[a],P[x],P[y])>0 else 1 if x!=y else 0))+[(a+2)%3]
def no_missing_in_fan(P,a,path,I):
 for x in I:
  for b,c in zip(path,path[1:]):
   z=orient(P[a],P[b],P[c]);assert z
   if all(orient(P[i],P[j],P[x])*z>0 for i,j in [(a,b),(b,c),(c,a)]):return False
 return True
def near_fan(P,Q,k=2):
 P,h,*_=geom(P);Q,h2,*_=geom(Q);assert h==h2==3 and len(P)==len(Q)
 n=len(P);I=range(3,n)
 # Precompute paths with legal missing subsets.
 for l in range(min(k,n-3)+1):
  Ps=[];Qs=[]
  for a in range(3):
   for L in combinations(I,l):
    x=tuple(path(P,a,L))
    if no_missing_in_fan(P,a,x,L):Ps.append((a,L,x))
    y=tuple(path(Q,a,L))
    if no_missing_in_fan(Q,a,y,L):Qs.append((a,L,y))
  for a,L,x in Ps:
   for b,R,y0 in Qs:
    for y in (y0,y0[::-1]):
     for perm in permutations(R):
      phi=[None]*n;phi[a]=b
      for u,v in zip(x+L,y+perm):phi[u]=v
      assert None not in phi and len(set(phi))==n
      Z=[Q[phi[u]] for u in range(n)]
      inner=split_with_interior(P,Z,x,L)
      if inner is None:continue
      E=inner|{edge(a,v) for v in x}
      ep=sorted(E);eq=sorted(edge(phi[u],phi[v]) for u,v in E)
      # Assert exactly l missing spokes, plus full independent correctness.
      assert len([1 for e in E if a in e])==n-1-l
      independent_check(P,Q,3,ep,eq,phi)
      return {'missed':l,'P':P,'Q':Q,'ep':ep,'eq':eq,'phi':phi}
 return None
if __name__=='__main__':
 H=[(0,0),(1000,0),(0,1000)]
 P=H+[(181,249),(181,444),(490,99),(679,292)]
 Q=H+[(504,263),(330,421),(371,334),(299,344)]
 assert near_fan(P,Q,0) is None
 z=near_fan(P,Q,2)
 print('known fan obstruction, near-fan witness:',z and z['missed'])
