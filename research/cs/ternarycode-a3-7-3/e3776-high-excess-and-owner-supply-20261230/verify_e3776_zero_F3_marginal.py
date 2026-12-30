"""Independent local obstruction for aggregate profile
E3=776,R=15,p=(5^6,14),F2=42,F3=0. Centered norm-one weight3 characters
equal 1 (sum100 => residue1 mod lambda, centered mean zero => mod
lambda^2; unique Eisenstein unit). Inverse Fourier forces exact triple
table from pair and single marginals, tested exhaustively over the
five possible pair f2 arrays."""
from itertools import product
def norm(a,b,c):return a*a+b*b+c*c-a*b-a*c-b*c
for p in (5,14):
 R=set()
 for a,b in product(range(101),repeat=2):
  c=100-a-b
  if c>=0 and norm(a,b,c)==3*p+1:
   for x,y,z in ((a,b,c),(b,c,a),(c,a,b)):
    if (y+2*z)%3==0:R.add((x,*sorted((y,z))))
 print('centered p',p,R)
 assert R==({(36,32,32)} if p==5 else {(36,29,35)})
def tables(r,c,f):
 out=[]
 normsum=norm(*r)+norm(*c);target=(10004+2*normsum+6*f)//9;assert 9*target==10004+2*normsum+6*f
 # row Jensen minima: use each cell in 0..38, four free entries,
 # reject squared norm and invalid nonnegative entries. Exact.
 for a,b,d,e in product(range(39),repeat=4):
  x=(a,b,r[0]-a-b,d,e,r[1]-d-e,c[0]-a-d,c[1]-b-e,r[2]-(c[0]-a-d)-(c[1]-b-e))
  if min(x)<0 or sum(v*v for v in x)!=target:continue
  assert sum(x[2::3])==c[2];out.append(x)
 return out
N=(36,32,32);S=(36,29,35)
A=tables(N,N,2);B=tables(N,S,2)
assert len(A)==5 and len(B)==5
def test(A,B,C,ni,nj,nk):
 h=[2,-1,-1]
 R=[]
 for i,j,k in product(range(3),repeat=3):
  z=9*(A[3*i+j]+B[3*i+k]+C[3*j+k])-3*(ni[i]+nj[j]+nk[k])+100+h[i]*h[j]*h[k]
  if z%27 or not 0<=z<=216:return None
  R.append(z//27)
 return R
n=0
for a,b,c in product(A,B,B):
 n+=test(a,b,c,N,N,S) is not None
assert n==0
print('VERIFIED no integer triple table for two normal and one special marked marginal: all',len(A)*len(B)**2,'possibilities refuted')
