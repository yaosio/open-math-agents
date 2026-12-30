from itertools import product
T={};W={}
for a,b in product(range(-32,33),repeat=2):
 if (a+b)%3!=1:continue
 f=(a*a-a*b+b*b-1)//3;k=(a%18,b%18)
 if k not in T or f<T[k]:T[k]=f;W[k]=(a,b)
assert len(T)==108 and 2*max(3*f+1 for f in T.values())<33**2
for a,b in sorted(T):print('charge',a,b,T[a,b],*W[a,b])
def crt(a2,a9):return next(a for a in range(18) if a%2==a2 and a%9==a9)
def implicants(tt):
 out=[]
 for v in (0,1):
  rem={i for i,z in enumerate(tt) if z==v};cs=[]
  for mask in range(4):
   for sub in range(4):
    if sub&~mask:continue
    covered={i for i in range(4) if i&mask==sub}
    if covered and all(tt[i]==v for i in covered):cs.append((covered,mask,sub))
  while rem:
   covered,m,s=max(cs,key=lambda x:(len(x[0]&rem),-x[1].bit_count()));assert rem&covered
   out.append((m,s,v));rem-=covered
 for i,x in enumerate(tt):assert {v for m,s,v in out if i&m==s}=={x}
 return out
maxextra=0
for k in range(1,8):
 nrows=0
 for A,B in product(range(3),range(9)):
  a=(1-3*A)*(-1 if k%2 else 1);b=B*(-1 if k%2==0 else 1);iv=pow(pow(2,k,9),-1,9)
  u=(a+b)*iv%9;v=2*b*iv%9;norm=(u*u-u*v+v*v)%9;assert norm in (1,4,7);q=2*((norm-1)//3)%3
  f=[]
  for i in range(4):
   aa=i%2;bb=i//2;base=([9,5,1] if not(aa or bb) else [0,2,4])[q]
   z=T[crt(aa,u),crt(bb,v)]-base;assert z>=0 and z%6==0
   f.append(z//6);maxextra=max(maxextra,z//6)
  for bit in range(3):
   for m,s,v in implicants([(z>>bit)&1 for z in f]):print('lut',k,A,B,bit,m,s,v);nrows+=1
 print('compact implication rows',k,nrows)
assert maxextra<8
print('max F',max(T.values()),'max extra',maxextra)
