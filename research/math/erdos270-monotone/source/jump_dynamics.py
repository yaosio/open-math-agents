"""Exact dynamics for monotone factorial series once f>=2.
A finite path ending constant is rational but does NOT satisfy f→∞.
No finite computation here proves that all rational paths terminate.
"""
from fractions import Fraction
from math import prod,gcd
from time import perf_counter
import itertools,random,sys
def denominator(n,k):
 assert n>=1 and k>=2
 return (k-1)*prod(range(n+1,n+k))
def tail(n,k):return Fraction(1,denominator(n,k))
def term(n,k):return Fraction(1,prod(range(n+1,n+k+1)))
def iroot(x,e):
 if e==1 or x<2:return x
 if e>=x.bit_length():return 1
 y=1<<((x.bit_length()+e-1)//e)
 while 1:
  z=((e-1)*y+x//pow(y,e-1))//e
  if z>=y:
   assert pow(y,e)<=x<pow(y+1,e)
   return y
  y=z
def locate_jump(deficit,k):
 """Largest n with T(n,k)>=deficit, or n=0 if no positive n works."""
 R=deficit.denominator//(deficit.numerator*(k-1))
 h=iroot(R,k-1)
 lo=max(0,h-k+1)
 hi=max(0,h-1)
 # If h-k+1>=1, its entire rising product is <=h^(k-1).
 # Any n>=h cannot satisfy, as n+1>h.
 while lo<hi:
  mid=(lo+hi+1)//2
  if denominator(mid,k)*deficit.numerator<=deficit.denominator:lo=mid
  else:hi=mid-1
 return lo
def largest_height(n,r,k):
 """Find largest l>=k with T(n,l)>=r, with no factor products beyond limit."""
 limit=r.denominator//r.numerator
 d=prod(range(n+1,n+k))
 l=k
 if (k-1)*d>limit:return k-1
 while l*d*(n+l)<=limit:
  d*=n+l;l+=1
 return l
def run(s,start=1,k=2,cap=100,bitcap=1000000):
 if not term(start,k)<s<=tail(start,k):return 'impossible-start',[]
 D=tail(start,k)-s
 out=[]
 while len(out)<cap:
  if D==0:return 'constant',out
  if D<0:return 'impossible',out
  if max(D.denominator.bit_length(),D.numerator.bit_length())>bitcap:return 'bits-cap',out
  n=locate_jump(D,k)
  if n<=start:return 'impossible',out
  r=tail(n,k)-D
  if r<=0:return 'gap-at-jump',out
  l=largest_height(n,r,k+1)
  if l<=k:return 'gap-between-heights',out
  if r<=term(n,l):return 'gap-inside-height',out
  out.append((n,l))
  D=tail(n,l)-r
  start=n;k=l
 return 'jump-cap',out
def sum_constant_tail(start,k,jumps):
 D=Fraction(0)
 for n,l in jumps:
  D+=tail(n,k)-tail(n,l);k=l
 return tail(start,2)-D
def naive(s,ncap=1000000,start=1,k=2):
 out=[]
 for n in range(start,ncap+1):
  if s==tail(n,k):return 'constant',out
  l=largest_height(n,s,k)
  if l<k or s<=term(n,l):return 'gap',out
  if l!=k:out.append((n,l));k=l
  s-=term(n,k)
 return 'ncap',out
if __name__=='__main__':
 from collections import Counter
 t=perf_counter()
 # Tiny rational control family, NOT an exhaustive proof for all denominators.
 best=[];rhist=Counter();depth=Counter()
 for q in range(2,401):
  for p in range(q//6+1,q//2+1):
   if gcd(p,q)!=1:continue
   s=Fraction(p,q);state,path=run(s)
   rhist[state]+=1;depth[len(path)]+=1
   if len(path)>len(best):
    best=path;print('new depth',len(path),s,state,'path',path,flush=True)
 print('rational diagnostic',rhist,'depths',depth,'elapsed',perf_counter()-t,flush=True)
 # Constructed rational controls: arbitrarily long plateaus and arbitrary jumps.
 jumps=[(101,3),(12345,4),(54321,5),(100000,7)]
 s=sum_constant_tail(1,2,jumps)
 t=perf_counter();state,p=run(s);fast=perf_counter()-t;assert (state,p)==('constant',jumps)
 t=perf_counter();state,p=naive(s,ncap=100001);slow=perf_counter()-t;assert (state,p)==('constant',jumps)
 print('same rational target, jump dynamics',fast,'per-index',slow,'speedup',slow/fast,flush=True)
 big=[(10**30,3),(10**60,4),(10**100,7)]
 s=sum_constant_tail(1,2,big);t=perf_counter();state,p=run(s)
 assert (state,p)==('constant',big)
 print('huge plateau control',len(p),'last index digits',len(str(p[-1][0])),'elapsed',perf_counter()-t)
