"""Exact minimum of (S*b mod D)+6*b, b positive. Euclidean lattice reduction."""
from math import gcd
def minimum(S,D,weight=6):
 assert D>0 and weight>0
 r=S%D
 if r==0:return weight,1,0
 b=d=1;u=r;v=D-r
 best=(u+weight*b,b,u)
 while u:
  if v<=u:
   q,u=divmod(u,v);b+=q*d
   if u+weight*b<best[0]:best=(u+weight*b,b,u)
  else:
   q=(v-1)//u;v-=q*u;d+=q*b
 assert (S*best[1])%D==best[2]
 return best
def test():
 checks=0
 for D in range(1,200):
  for S in range(D):
   for w in (1,2,6,20):
    a=minimum(S,D,w)
    brute=min(((S*b)%D+w*b,b,(S*b)%D) for b in range(1,D//gcd(S,D)+1))
    assert a[0]==brute[0],(S,D,w,a,brute)
    checks+=1
 print('Exact minima brute-verified',checks,flush=True)

def run(R,C,start,len_,S=0,D=1):
 for i in range(start,start+len_):
  g=gcd(C,i)
  if g==1:
   C+=i+R;S+=D
  else:
   C//=g;D*=g
 return C,S,D
if __name__=='__main__':
 test()
