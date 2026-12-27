"""Independent integer replay of Astra's rank-bound formulas, with established |W_A|<=16.
No point-set enumeration; n9=n10=0. Derived from user-supplied proof.md, not an unrestricted proof.
"""
from itertools import combinations
from functools import cache
from math import comb
def rank(rows):
 piv={}
 for x in rows:
  while x:
   i=x.bit_length()-1
   if i in piv:x^=piv[i]
   else:piv[i]=x;break
 return len(piv)
@cache
def lower(r,k):
 sets=[sum(1<<i for i in s)for s in combinations(range(r),k)]
 rows=[]
 for x in sets:
  y=0
  for j,z in enumerate(sets):
   if not(x&z) and all(((x|z)>>a)&3 in (0,3)for a in range(0,r,2)):y|=1<<j
  rows.append(y)
 return rank(rows)+2*sum(comb(r,i)for i in range(k))

# Necessary moments of Fourier transforms of the two disjoint excess support sets.
# q=1_{e=1}, t=1_{e=2}. |q|=202-2D, |t|=D; E=qhat+2 that.
# That sum modulo 4 gives centroid signature: I counts characters with That!=D mod4.
import numpy as np
DIRECTIONS=np.array([(a,b,c,d) for a in (-8,-4,0,4,8) for b in (-1,0,1) for c in (-4,-2,0,2,4) for d in (-128,-64,-32,0,32,64,128) if a or b or c or d],dtype=np.int64)
@cache
def support(D):
 p=202-2*D;L=[];H=[]
 for k in range(9):
  E=2*k*k-24;vals=[]
  for z in range(-D,D+1,2):
   if abs(E-2*z)<=p:
    vals.append([z,z*z,E*z,int((z-D)%4!=0)])
  if not vals:
   L.append(np.full(len(DIRECTIONS),10**9,dtype=np.int64));H.append(np.full(len(DIRECTIONS),-10**9,dtype=np.int64))
  else:
   V=np.array(vals,dtype=np.int64)@DIRECTIONS.T;L.append(V.min(axis=0));H.append(V.max(axis=0))
 return np.array(L),np.array(H)
def supports(D,counts,target):
 L,H=support(D);n=np.array(counts,dtype=np.int64)
 x=n@L;y=n@H;t=np.array(target,dtype=np.int64)@DIRECTIONS.T
 return bool(np.all(x<=t)&np.all(t<=y))
def globalmom(D,n):
 return any(supports(D,n,(-D,1024*D-D*D,2048*D-202*D,k))for k in [0,512])
def localmom(D,d,C,no,ne):
 if not globalmom(D,[a+b for a,b in zip(no,ne)]):return False
 if d==-1:return True
 L,H=support(D)
 no=np.array(no,dtype=np.int64);ne=np.array(ne,dtype=np.int64)
 lo=no@L;hi=no@H;le=ne@L;he=ne@H
 for ct in range(0,min(D,C//4)+1,2):
  for x in range((C-4*ct)//4+1):
   cq=C-4*ct-4*x
   if cq+x>202-2*D or ct+x>D:continue
   for i,j in [(0,0),(0,512),(256,256)]:
    O=np.array([512*int(d==2)-D,512*(D+ct)-D*D,512*(2*D+2*ct+x)-202*D,i],dtype=np.int64)@DIRECTIONS.T
    if not (np.all(lo<=O) and np.all(O<=hi)):continue
    J=np.array([-512*int(d==2),512*(D-ct),512*(2*D-2*ct-x),j],dtype=np.int64)@DIRECTIONS.T
    if np.all(le<=J) and np.all(J<=he):return True
 return False
@cache
def even(d,r,cap,flag):
 s=2**(r//2);ans={}
 for b in (-512//s,0,512//s):
  for n6 in range(150):
   for n8 in range(30):
    n0=16*(d-4)+3*b//8+2*n6+3*n8
    n2=(512-b)//2-n6;n4=(512+b)//2-n0-n8
    if min(n0,n2,n4)<0:continue
    f=n0+n8
    if r<=4 and (0<f<16 or 16<f<24):continue
    if flag==64 and r==2 and b>0 and f==52:continue
    if flag and r==4 and b>0 and f<80 and f%16:continue
    if r==6 and f<16 and f!=8:continue
    if r==8 and f<20:continue
    W2=256+16*d+n0+10*n6+45*n8
    if W2>808:continue
    E=[(-24,n0),(-16,n2),(8,n4),(48,n6),(104,n8)]
    assert sum(v for _,v in E)==512 and sum(k*v for k,v in E)==-512*d
    assert sum(k*k*v for k,v in E)==256*W2
    signed=s*(1536-b-8*(n0+2*n6-3*n8))
    if signed%128:continue
    J=signed//128+((b>0)-(b<0))*d
    cells=s*s-int(b!=0)
    if cells==0 and J:continue
    if cap and abs(J)>2*cells:continue
    q,t=divmod(abs(J),max(1,cells));cost=comb(d,2)+cells*comb(q,2)+t*q
    if flag==64 and r==4 and b>0 and (n0,n8,n6)==(16,0,8):
     cost=max(cost,comb(d,2)+(16+5*J-135+1)//2)
    cnt=(n0,0,n2,0,n4,0,n6,0,n8);ans.setdefault(W2,[]).append((cost,cnt))
 return ans

def odd(d,r,D,cap):
 full=d==-1;s=2**(r//2);L=1024 if full else 512
 minR=L//8 if r<4 else L//(s*s)*lower(r,(r-4)//2)
 minP=0 if r<4 else lower(r,2)
 if cap and minP>202-2*D:return
 # From component bounds on the normalized quadratic Walsh transform.
 neg=(s*s-s)//2
 lo=-neg if full else (-(neg+d+1)if neg else 0)
 P=202+2*D
 for m in range(max(-50,lo),51):
  for n7 in range(100):
   R=(196+64*m//s if full else 100-16*d+32*m//s)+4*n7
   if not minR<=R<=L or R-1<n7:continue
   if r<=2 and L//8<R<3*L//16:continue
   if r<=2 and R==100 and L==512:continue
   if r==4 and L//8<R<L//8+L//64:continue
   if r==6 and L//8<R<10*L//64:continue
   if r==4 and R<L//8 and R!=L//16:continue
   if r==6 and R==64 and n7<=3:continue
   if r==6 and R==L//8 and abs(m)>2+48*64//L:continue
   if r==4 and R==L//16 and abs(m)*R>2*R+48-16*n7:continue
   n1=R-1-n7
   n5,rem=divmod(L*(0 if full else d)-202+22*n1-74*n7+6*(L-R),32)
   if rem or not 0<=n5<=L-R:continue
   n3=L-R-n5
   E=[(-22,n1),(-6,n3),(26,n5),(74,n7),(202,1)]
   assert sum(v for _,v in E)==L and sum(x*v for x,v in E)==L*max(d,0)
   O2,nrem=divmod(2*sum(x*x*v for x,v in E),L)
   if nrem:continue
   if full:
    if O2!=2*P:continue
    if cap and not globalmom(D,[0,n1,0,n3,0,n5,0,n7,0]):continue
   else:
    if O2>4*P:continue
    if (O2-2*P)%4 or (O2-2*P)//2%3!=(2-d)%3:continue
    W2=4*P-O2
    if W2>2*P:continue
    ev=even(d,r,cap,R if R in (32,64) else 0).get(W2,[])
    if not any(cost<=D and (not cap or localmom(D,d,(O2-2*P)//2,[0,n1,0,n3,0,n5,0,n7,0],cnt)) for cost,cnt in ev):continue
   yield (R,m,n1,n3,n5,n7,O2)

def feasible(d,r,D,cap):
 return next(odd(d,r,D,cap),None)

if __name__=='__main__':
 for r in (4,6,8,10):print('Gram',r,lower(r,(r-4)//2),lower(r,2))
 for cap,dmax,Dmax in [(True,2,101)]:
  print('cap3' if cap else 'uncapped (except established multiplicity<=10 and Walsh<=16)',flush=True)
  for d in range(-1,dmax+1):
   for r in range(0,11 if d==-1 else 9,2):
    allowed=[D for D in range(max(2,comb(max(d,0),2)+(2-comb(max(d,0),2))%3),Dmax+1,3) if feasible(d,r,D,cap)]
    print(d,r,('none' if not allowed else (min(allowed),max(allowed),len(allowed))),flush=True)
