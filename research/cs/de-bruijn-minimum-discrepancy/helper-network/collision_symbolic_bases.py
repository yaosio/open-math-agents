"""All-order finite bases of collision run patterns (two mean equations).

For rank two, enumerate primitive nonnegative kernel rays supported
on <=3 columns (basic feasible solutions of Az=0, sum(z)=1).
Any feasible nonnegative solution is a convex combination of basic
vertices plus a nonnegative combination of these rays. An integer
solution irreducible under ray subtraction has each ray coefficient
<1 in any such representation, providing explicit coordinate bounds.
Enumerating bounded irreducible solutions is exact, not N-search.
"""
from sorted_symbolic_bases import *
from fractions import Fraction
from itertools import combinations,product
from functools import lru_cache
def det(a,b):return a[0]*b[1]-a[1]*b[0]
def ray_vector(d,ix,coeff):return tuple(coeff[ix.index(i)]if i in ix else 0 for i in range(d))
@lru_cache(None)
def rays(C):
 d=len(C);R=set()
 for i,a in enumerate(C):
  if a==(0,0):R.add(ray_vector(d,(i,),(1,)))
 for i,j in combinations(range(d),2):
  a,b=C[i],C[j]
  if det(a,b)or a==(0,0)or b==(0,0):continue
  k=next(i for i,x in enumerate(a)if x)
  if a[k]*b[k]>=0:continue
  g=gcd(a[k],b[k]);R.add(ray_vector(d,(i,j),(abs(b[k])//g,abs(a[k])//g)))
 for i,j,k in combinations(range(d),3):
  a,b,c=C[i],C[j],C[k];X=(det(b,c),det(c,a),det(a,b))
  if not(all(x>0 for x in X)or all(x<0 for x in X)):continue
  g=reduce_gcd(X);R.add(ray_vector(d,(i,j,k),tuple(abs(x)//g for x in X)))
 return tuple(sorted(R))
def reduce_gcd(X):
 g=0
 for x in X:g=gcd(g,x)
 return g
@lru_cache(None)
def irreduc(C,b):
 d=len(C);R=rays(C)
 if not C:return (((),R),)if b==(0,0)else ()
 pairs=[(i,j)for i,j in combinations(range(d),2)if det(C[i],C[j])]
 if not pairs:
  a=next((x for x in C if x!=(0,0)),None)
  if a is None:return ((tuple(0 for _ in C),R),)if b==(0,0)else ()
  if det(a,b):return ()
  j=0 if a[0] else 1
  return tuple((z,p)for z,p in irreducibles(tuple(x[j]for x in C),b[j]))
 # Exact feasible vertices with at most two nonzero coordinates.
 V=[]
 for i,j in pairs:
  a,c=C[i],C[j];D=det(a,c);x=Fraction(det(b,c),D);y=Fraction(det(a,b),D)
  if x>=0 and y>=0:V.append(ray_vector(d,(i,j),(x,y)))
 if not V:return ()
 B=[int(max(v[i]for v in V)+sum(r[i]for r in R))for i in range(d)]
 piv=max(pairs,key=lambda ij:(B[ij[0]]+1)*(B[ij[1]]+1));free=[i for i in range(d)if i not in piv]
 i,j=piv;a,c=C[i],C[j];D=det(a,c);out=[]
 for vals in product(*(range(B[k]+1)for k in free)):
  z=[0]*d
  for k,v in zip(free,vals):z[k]=v
  if any(not r[i]and not r[j]and all(x>=y for x,y in zip(z,r))for r in R):continue
  rem=tuple(b[h]-sum(C[k][h]*z[k]for k in free)for h in range(2));x=det(rem,c);y=det(a,rem)
  if x%D or y%D:continue
  z[i]=x//D;z[j]=y//D
  if not 0<=z[i]<=B[i]or not 0<=z[j]<=B[j]:continue
  if any(all(x>=y for x,y in zip(z,r))for r in R):continue
  out.append((tuple(z),R))
 return tuple(out)
from rare_collision import lift,add
def bases(pat):
 b,c,q,I,J,A,B,P,Q,bounded,degree,BD=pat
 bounded=set(map(tuple,bounded));types=[(0,a)for a in P]+[(1,a)for a in Q];m=len(types)
 U=[i for i,t in enumerate(types)if t not in bounded];D=[i for i,t in enumerate(types)if t in bounded]
 cols=[(lift(a,I)-1,lift(add(a,q+1-z),J)-1)for z,a in types]
 target=(2-A-lift(c,I),2-B-lift(add(b,1+q),J))
 for x in product(range(1,BD+1),repeat=len(D)):
  if sum(x)>BD:continue
  L=[1]*m
  for i,v in zip(D,x):L[i]=v
  rem=tuple(target[j]-sum(a*C[j]for a,C in zip(L,cols))for j in range(2))
  for z,pumps in irreduc(tuple(cols[i]for i in U),rem):
   X=L[:];d=len(pumps);S=[(0,)*d for _ in X]
   for k,i in enumerate(U):X[i]+=z[k];S[i]=tuple(r[k]for r in pumps)
   Z=(0,)*d
   seg=[(b,1,Z)]+[(a,X[i],S[i])for i,a in enumerate(P)]+[(c,1,Z)]+[(a,X[i+len(P)],S[i+len(P)])for i,a in enumerate(Q)]
   # The second orientation is a twisted rotation at c, then q translation.
   seg2=[((c+q)%5,1,Z)]+[((a+q)%5,X[i+len(P)],S[i+len(P)])for i,a in enumerate(Q)]+[((b+1+q)%5,1,Z)]+[((a+1+q)%5,X[i],S[i])for i,a in enumerate(P)]
   # validate actual base; both normalized repairs as in original make().
   H=tuple(a for a,l,V in seg for _ in range(l));G=tuple(a for a,l,V in seg2 for _ in range(l))
   assert word_source(H)is not None and word_source(G)is not None and key(H)==key(G),(pat,H,G)
   if H==G and not any(any(p)for p in S):continue
   yield tuple(seg),tuple(seg2)
def main():
 t=time.monotonic();P=json.load(open(prev/'rare_collision_patterns.json'));Q=set()
 for j,p in enumerate(P):
  Q.update(bases(p))
  if j%100==0:print('patterns',j,'families',len(Q),'seconds',round(time.monotonic()-t,3),flush=True)
 print('ALL COLLISION FAMILIES',len(Q),'pump histogram',Counter(len(a[0][2])for a,b in Q),'max base N',max(sum(l for a,l,V in H)for H,G in Q),'sec',round(time.monotonic()-t,3),flush=True)
 json.dump(sorted(Q),open('collision-symbolic-bases.json','w'),separators=(',',':'))
if __name__=='__main__':main()
