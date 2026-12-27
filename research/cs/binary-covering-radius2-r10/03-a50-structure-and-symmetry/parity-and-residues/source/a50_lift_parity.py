"""Linear parity equations from exact projected pair-count buckets."""
import collections,json
core=[0,1,2,4,8,15]
def parity_system(P,k):
 dim=6+k;M=1<<dim;need=1<<(9-dim)
 count=[0]*M;coeff=[0]*M
 for i,x in enumerate(P):
  for j in range(i):
   d=x^P[j];count[d]+=1;coeff[d]^=(1<<i)|(1<<j)
 R=[]
 for d in range(M):
  if count[d]==2*need-(d==0):
   R.append(coeff[d]|((need&1)<<50))
 for i,x in enumerate(core):R.append((1<<i)|(((x>>k)&1)<<50))
 span={0}
 for i in range(6,50):
  x=P[i]&63
  if x not in span:span|={v^x for v in span};R.append(1<<i)
 B={}
 for r in R:
  z=r&((1<<50)-1)
  while z:
   k=z.bit_length()-1
   if k in B:r^=B[k];z=r&((1<<50)-1)
   else:B[k]=r;break
  if z==0 and r>>50:return None,len(B)
 return B,len(B)
if __name__=='__main__':
 C=collections.Counter()
 for l in open('a50-target-q7-profiles.log'):
  P=list(map(int,l[5:].strip().strip(',').split(',')));B,r=parity_system(P,1);C['inconsistent' if B is None else 50-r]+=1
 print(C)
