from itertools import product
from collections import Counter
T={};W={}
for a,b in product(range(-48,49),repeat=2):
 if (a+b)%3!=1:continue
 n=a*a-a*b+b*b;assert n%3==1
 f=(n-1)//3;k=(a%36,b%36)
 if k not in T or f<T[k]:T[k]=f;W[k]=(a,b)
assert len(T)==432 and 2*max(3*f+1 for f in T.values())<49**2
M={0:[9,5,1],1:[0,8,4],3:[6,2,10]}
for a,b in sorted(T):print('charge',a,b,T[a,b],*W[a,b])
# Small shared BDD for four-bit residual charge lookup, conditioned
# on 3*9 distinct mod9 states. Count structure independent of solver.
def crt(a4,a9):return next(a for a in range(36) if a%4==a4 and a%9==a9)
def bdd(tt,depth,memo):
 if not any(tt):return 0
 if all(tt):return 1
 a=bdd(tt[::2],depth+1,memo);b=bdd(tt[1::2],depth+1,memo)
 if a==b:return a
 k=(depth,a,b)
 if k not in memo:memo[k]=len(memo)+2
 return memo[k]
for k in range(1,8):
 memo={};mx=0
 for A,B in product(range(3),range(9)):
  a=(1-3*A)*(-1 if k%2 else 1);b=B*(-1 if k%2==0 else 1);iv=pow(pow(2,k,9),-1,9)
  u=(a+b)*iv%9;v=2*b*iv%9;norm=(u*u-u*v+v*v)%9
  assert norm in (1,4,7);q=2*((norm-1)//3)%3
  f=[]
  for i in range(16):
   aa=i%4;bb=i//4
   base=M[(aa*aa-aa*bb+bb*bb)%4][q]
   z=T[crt(aa,u),crt(bb,v)]-base;assert z>=0 and z%12==0
   f.append(z//12);mx=max(mx,z//12)
  for bit in range(4):bdd([(z>>bit)&1 for z in f],0,memo)
 print('support',k,'BDD nodes',len(memo),'max extra',mx)
print('max F',max(T.values()))
def implicants(tt):
 out=[]
 for v in (0,1):
  rem={i for i,z in enumerate(tt) if z==v}
  cs=[]
  for mask in range(16):
   for sub in range(16):
    if sub&~mask:continue
    covered={i for i in range(16) if i&mask==sub}
    if covered and all(tt[i]==v for i in covered):cs.append((covered,mask,sub))
  while rem:
   covered,m,s=max(cs,key=lambda x:(len(x[0]&rem),-x[1].bit_count()))
   assert covered&rem
   out.append((m,s,v));rem-=covered
 for i,x in enumerate(tt):
  es={v for m,s,v in out if i&m==s};assert es=={x}
 return out
for k in range(1,8):
 nrows=0
 for A,B in product(range(3),range(9)):
  a=(1-3*A)*(-1 if k%2 else 1);b=B*(-1 if k%2==0 else 1);iv=pow(pow(2,k,9),-1,9)
  u=(a+b)*iv%9;v=2*b*iv%9;norm=(u*u-u*v+v*v)%9;q=2*((norm-1)//3)%3
  f=[]
  for i in range(16):
   aa=i%4;bb=i//4;base=M[(aa*aa-aa*bb+bb*bb)%4][q];f.append((T[crt(aa,u),crt(bb,v)]-base)//12)
  for bit in range(4):
   for m,s,v in implicants([(z>>bit)&1 for z in f]):print('lut',k,A,B,bit,m,s,v);nrows+=1
 print('compact implication rows',k,nrows)
