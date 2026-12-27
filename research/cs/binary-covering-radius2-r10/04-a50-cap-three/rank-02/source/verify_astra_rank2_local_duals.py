"""Independent integer replay of small local rank-two dual certificates."""
import json
from itertools import product
from math import comb
def rm(w,n):
 if not 0<=w<=2**n:return False
 w=min(w,2**n-w)
 if w==0:return True
 d=1<<(n-3)
 if w<d or w%(1<<((n-1)//3)):return False
 return w>=2*d or not ((2*d-w)&(2*d-w-1))
def energyL(R,k):
 n1=R-1-k;n5,rr=divmod(-202+22*n1-74*k+6*(1024-R),32);assert rr==0;n3=1024-R-n5
 x=20200+4*sum(n*t*(2*t*t-24)for t,n in [(1,n1),(-3,n3),(5,n5),(-7,k)])
 assert x%1024==0
 return x//1024
def exact(d,cols,b):
 y=d['y'];assert b==d['b'];assert sum(a*x for a,x in zip(y,b))==d['rhs']<0
 assert all(sum(a*x for a,x in zip(y,c))>=0 for c in cols)
def local(path,special):
 d=json.load(open(path));D,R,k,m=(d[x]for x in ('D','R','n7','m'));cols=[]
 for l,e,V in product(range(-1,4),range(3),range(-k,k+1,2)):
  h=32*l+4*(1+V)-32*e
  if abs(h)>R or (R+h)%2 or not rm((R+h)//2,9)or not rm((R-h)//2,9):continue
  if special and ((k-V)//2%4 or h not in (-96,-32,0,32,96)):continue
  c=[1,l,l*l,int(e==0),int(e==1),int(e==2),V,V*V,l*V,e*V,h,h*h,e*l,int(l==2)+6*int(l==3)]
  if special:c.extend(int(h==q)for q in (-96,-32,0,32,96))
  cols.append(c)
 b=[1023,100-m,200-m*m,821+D,202-2*D,D,-k,1024*k-k*k,-28*k-m*k,74*k,1024-R,1024*R-R*R,energyL(R,k),18-int(m==2)-6*int(m==3)]
 if special:b += [4,21,960,28,10]
 slack=[0]*len(b);slack[13]=1;cols.append(slack);exact(d,cols,b)
 print('PASS',D,R)
for p in ('astra-rank2-cert-D77-R192.json','astra-rank2-cert-D89-R240.json','astra-rank2-cert-D95-R264.json'):local(p,False)
for p in ('astra-rank2-R224-cert-D89.json','astra-rank2-R224-cert-D101.json'):local(p,True)
# First-level projection certificates for R272, then normalized remaining cases.
def inv(vals):
 n=len(vals);ans=[]
 for p in range(n):
  v=sum(x*(-1)**((p&i).bit_count()%2)for i,x in enumerate(vals)); assert v%n==0;ans.append(v//n)
 return ans
D=101;R=272;m=2;k=3;closed=set()
for d in json.load(open('astra-rank2-R272-certs.json')):
 r=d['rank'];o=tuple(d['others'])
 Y=[25,-7,-7,-7]if r==2 else [25,-7,-7,o[0],-7,o[1],o[2],o[3]]
 L=inv([4*t for t in Y]);T=inv([101]+[t*t-12 for t in Y[1:]])
 L[0]-=m;n=2**r;S=[1,2,3]if r==2 else [1,2,4];cols=[]
 for p,l,t in product(range(n),range(-1,4),(0,1)):
  V=sum((-1)**((p&s).bit_count()%2)for s in S);h=32*l+4*(1+V)-64*t
  if abs(h)>R or (R+h)%2 or not rm((R+h)//2,9)or not rm((R-h)//2,9):continue
  cols.append([l*l,h,h*h,2*t*l,int(l==2)+6*int(l==3)]+[x if q==p else 0 for q in range(n)for x in (1,l,t)])
 b=[200-m*m,1024-R,1024*R-R*R,energyL(R,k),18-int(m==2)-6*int(m==3)]
 for p in range(n):b += [1024//n-int(p==0),L[p],T[p]]
 slack=[0]*len(b);slack[4]=1;cols.append(slack);exact(d,cols,b);closed.add((r,o))
assert len(closed)==51
rest=set(product((1,-3,5),repeat=4))-{o for r,o in closed if r==3}
reps={tuple(sorted(o[:3]))+(o[3],) for o in rest}
assert (2,())not in closed and len(rest)==30 and len(reps)==11
assert reps=={tuple(map(int,l.split()))for l in open('astra-rank2-R272-r3-reps.txt')}
print('PASS 51 exact local projections, remaining 30 rank3 and one rank2 covered by coset certificates')
