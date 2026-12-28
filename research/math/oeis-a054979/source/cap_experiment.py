from fractions import Fraction as F
from math import log,log1p
def primes(n):
 s=bytearray(b'\1')*(n+1);s[:2]=b'\0\0'
 for i in range(2,int(n**.5)+1):
  if s[i]: s[i*i::i]=b'\0'*((n-i*i)//i+1)
 return [i for i in range(5,n) if s[i]]
def v2(x):return (x&-x).bit_length()-1
def caps(p,t):
 l=F(t+1,t); high=1+F(1,p*p*(p-1))
 c3=(1+F(1,p*p))/l
 c4=1+F(1,p*p)+F(1,p**3) if p%3==2 else F(1)
 no2=max(high,c3,c4)
 c2=(1+F(1,p))/l**v2(p+1) if p%3==1 else F(1)
 return max(no2,c2),no2
def run(t):
 ps=primes(t); d={p:caps(p,t) for p in ps}
 ex=[p for p in ps if d[p][0]>d[p][1]]
 # exact conflict q^2 | p+1 for exp=2 both
 edges=[]
 for p in ex:
  for q in ex:
   if q*q>p+1:break
   if (p+1)%(q*q)==0:
    penalty=max(d[p][1]/d[p][0],d[q][1]/d[q][0])
    edges.append((penalty,p,q))
 edges.sort()
 used=set(); pairs=[]
 for r,p,q in edges:
  if p not in used and q not in used: used.update([p,q]);pairs.append((r,p,q))
 prod=F(1)
 for p in ps:prod*=d[p][0]
 base=prod*F(2*(t-1),2*(t-1)-1)
 for r,_,_ in pairs: prod*=r
 cap=prod*F(2*(t-1),2*(t-1)-1)*(1+F(1,2**114))
 a=int(log(2/float(cap))/log1p(1/t))
 a_base=int(log(2/float(base))/log1p(1/t))
 print(t,len(ps),len(ex),len(edges),len(pairs),a_base,a,flush=True)
 return a,cap,pairs
if __name__=='__main__':
 for t in range(1000,12001,500):run(t)
