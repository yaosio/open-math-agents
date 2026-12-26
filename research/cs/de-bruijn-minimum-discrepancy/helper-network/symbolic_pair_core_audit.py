"""Universal A_w/A_(w+1) pair gadget and disjoint core catalogue.
Safety: n=2w+3+v, w=1+u, u,v>=0. Check affine histogram inequalities
at the endpoints of each phase interval; all intermediate values are
linear. The two swap transitions are fixed buffer identities. The
successor cycle visits all 2*5 phase segments by alternating orbit and
advancing translation (gcd(2,5)=1).
"""
from symbolic_core_catalogue import BASE,HALF,match_template
from affine_orbit_conflict import signature,may_collide
from collections import Counter

def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def nn(x):return min(x)>=0
Z=(0,0,0);one=(1,0,0);two=(2,0,0);n=(5,2,1);w=(1,1,0);t=sub(sub(n,w),one)
def check(hist,z):
 C=[add(h,(a,0,0))for h,a in zip(hist,z)];assert all(nn(sub(n,x))for x in C),(hist,z,C)
 for i in range(5):
  h=add(C[i],C[(i+1)%5]);assert nn(sub(h,two))and nn(sub(add(n,two),h)),(hist,z,h)
def rot(z):return (z[-1],)+z[:-1]
def pair():
 ZA=(0,1,1,1,2);ZB=(2,1,1,1,0)
 for name,a,b,z in [('A',add(t,one),w,ZA),('B',t,add(w,one),ZB)]:
  # First phase interval j in [0,t], only zeros shifted.
  for j in (Z,t):check([sub(a,j),j,Z,b,Z],z)
  # Second interval j in [t+1,n], zeros all shifted, some 3s shifted.
  for j in (add(t,one),n):check([Z,a,Z,sub(n,j),sub(j,a)],rot(z))
  print(name,'uniform affine histogram safety',flush=True)
 q=list(ZA);q[1]+=1;q[4]-=1;assert tuple(q)==rot(ZB)
 q=list(ZB);q[4]+=1;q[1]-=1;assert tuple(q)==rot(ZA)
 print('both pair buffer recurrence identities pass',flush=True)

def shift(S,nmin=17):
 N=sum(l for a,l,P in S);D=sum(P[0]for a,l,P in S);k=max(0,(nmin-N+D-1)//D)
 return tuple((a,l+k*P[0],P)for a,l,P in S)
def audit_catalogue():
 for b in (5,7):
  A=[shift(S)for S in BASE[b] if signature(S)[0]==(2,2)]
  widths=[]
  for S in A:
   _,Zs=signature(S)
   q=Zs[0];constant=[v[0]+1 for v in q if v[1]==0];assert len(constant)==1; widths.extend(constant)
  assert sorted(widths)==list(range(1,b//2+1));print('base',b,'isolated weights',sorted(widths),flush=True)
  # Check marker P and two leaf-conflict orbits for all N>=17.
  for tail in ((1,0),(1,0,0),(1,1,0)):
   S=((0,17-len(tail),(1,)),)+tuple((a,1,(0,))for a in tail)
   assert any(match_template(S,T)for T in BASE[b]),(b,tail)
  # Half helper is non-A and distinct from every pumped base orbit.
  X=shift(HALF,18)
  assert not any(may_collide(X,shift(T))for T in BASE[b]),('half helper overlap',b)
  # Other half-triple orbits are the top weights h-1,h, distinct
  # from base weights and pair gadget weights by construction.
  assert signature(X)[0]!=(2,2)
  print('base',b,'special markers and non-A half-helper separation verified',flush=True)
if __name__=='__main__':pair();audit_catalogue()
