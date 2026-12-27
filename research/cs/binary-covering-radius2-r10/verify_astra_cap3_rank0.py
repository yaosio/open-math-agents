"""Exact arithmetic verification of the four spectra and local contradictions."""
def rm(w,n):
 if not 0<=w<=2**n:return False
 w=min(w,2**n-w)
 if not w:return True
 m=2**(n-3)
 if w<m or w%(2**((n-1)//3)):return False
 return w>=2*m or not ((2*m-w)&(2*m-w-1))
rows=[]
for m in (0,1):
 for k in range(1024):
  n1=195+64*m+3*k;n3=545-96*m-3*k;n5=283+32*m-k
  if min(n1,n3,n5)<0:continue
  assert n1+n3+n5+k==1023
  assert 25+n1-3*n3+5*n5-7*k==512*m
  assert 625+n1+9*n3+25*n5+49*k==12800
  P=202**2+22**2*n1+6**2*n3+26**2*n5+74**2*k
  D,rem=divmod(P-1024*202,2048)
  if rem or not 0<=D<=101 or D%3!=2:continue
  R=n1+k+1
  if rm(R,10):rows.append((D,R,k,m))
assert set(rows)=={(89,224,7,0),(95,264,1,1),(101,240,11,0),(101,272,3,1)}
def types(R,k,ev):
 return [(a,e,V,h) for a in (0,1) for e in ev for V in range(-k,k+1,2) if (h:=64*a+4*(1+V)-32*e)%2==0 and rm((R+h)//2,9) and rm((R-h)//2,9)]
assert {V for a,e,V,h in types(224,7,range(3))}=={7,-1}
assert (50-7*14)//8==-6
assert all(a for a,e,V,h in types(264,1,range(3)) if e==2) and 95>50
assert 240>64+4*(1+11)
assert all(a==e//2 for a,e,V,h in types(272,3,(0,2)) if V!=3)
assert all(13-(t-1)**2!=-51 for t in (1,-3,5))
assert (50-3*14)//4==2 and (101+3*37)//4==53
assert 201*16**2+80**2+53*48**2 < 1024*272-272**2
print('PASS all four rank-zero cap3 zero-XOR spectra excluded')
