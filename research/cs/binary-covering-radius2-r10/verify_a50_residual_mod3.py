from math import comb
def exact(cap):
 best=-1;wit=None;patterns=0
 def sq(cnt,base,k):
  # k is number of increments of size3. Convexity: fill one cell at a time.
  c=(cap-1-base)//3
  if k<0 or k>cnt*c:return None
  if c==0:return cnt*base**2
  full,k=divmod(k,c)
  return full*(base+3*c)**2+(cnt-full)*base**2+(6*base*k+9*k*k)
 for p in range(0,203,3):
  for n in range(2,102,3):
   if p+n<50 or p+2*n>202:continue
   z=1023-p-n;S=comb(p,2)+comb(n,2);X=p*n
   if 2*S+X<2*z+p or S+2*X<z+2*p or S+X<z+p:continue
   if cap<3:continue
   k=(202-p-2*n)//3
   if (202-p-2*n)%3:continue
   local=-1
   # Each residue0 cell can absorb up to floor((cap−1)/3) increments.
   max0=(cap-1)//3
   for i in range(min(k,p*((cap-2)//3))+1):
    P=sq(p,1,i)
    for j in range(min(k-i,n*((cap-3)//3))+1):
     N=sq(n,2,j);r=k-i-j
     if not max0 and r:continue
     if max0:
      h,x=divmod(r,max0);M=9*(h*max0**2+x*x)
     else:M=0
     score=P+N+M
     if score>local:local=score
     if score>best:best=score;wit=(p,n,i,j,r)
   if local>=0:patterns+=1
 return best,wit,patterns
for cap in range(2,12):print(cap,exact(cap),flush=True)
# Verify residue theorem on random positive covering sets, independently by convolution.
import random
for dim in (2,4,6):
 size=1<<dim
 for _ in range(100):
  A=random.sample(range(size),random.randrange(max(2,size//2+1),size+1))
  m=[0]*size
  for i,x in enumerate(A):
   for y in A[:i]:m[x^y]+=1
  assert min(m[1:])>=1
  R=[0]+[v-1 for v in m[1:]]
  for x in range(size):
   lhs=sum(R[y]*R[y^x] for y in range(size))%3
   rhs=([R[x],2+(x==0),2*R[x]+2][len(A)%3])%3
   assert lhs==rhs
print('random theorem checks passed')
