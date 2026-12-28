# Construct a pure-A halting ray in any residue class (u,v) modulo m.
# Returns epsilon and length k in compressed form; no huge integers needed.
# See SEMILINEAR-BARRIER.md for the number-theoretic proof.
from math import gcd,lcm,isqrt
import random,time,sys
def factor(m):
 out=[];p=2
 while p*p<=m:
  j=0
  while m%p==0:m//=p;j+=1
  if j:out.append((p,j))
  p+=1 if p==2 else 2
 if m>1:out.append((m,1))
 return out
def order4(p):
 r=p-1
 for q,_ in factor(r):
  while r%q==0 and pow(4,r//q,p)==1:r//=q
 return r
def ce(k,e,m):
 z=pow(4,k+1,9*m)
 assert (z-1)%3==0 and (z-4-3*k)%9==0
 return ((z-1)//3)%m,(e+(z-4-3*k)//9)%m
def L(k,e,u,v,m):
 c,E=ce(k,e,m)
 return (c*u-v-E)%m
def solve(u,v,m):
 assert m>=1
 fs=factor(m)
 e=0
 if any(p==3 for p,j in fs):
  e=next(e for e in (0,1) if any((k-u)%3 and L(k,e,u,v,3)==0 for k in range(3)))
 k=0;period=1
 for p,j in fs:
  if p==2:
   d=2**j;k=j
   c,_=ce(k,e,d);assert c%2
   k+=L(k,e,u,v,d)*pow(c,-1,d)%d
   period=d
   assert L(k,e,u,v,d)==0
  elif p==3:
   assert gcd(period,p)==1
   k+=period*next(t for t in range(3) if (k+period*t-u)%3 and L(k+period*t,e,u,v,3)==0)
   for s in range(1,j):
    d=3**s;r=L(k,e,u,v,d*3);assert r%d==0
    slope=period*(u-k)%3;assert slope
    t=(-r//d)*pow(slope,-1,3)%3
    k+=period*d*t
    assert L(k,e,u,v,3*d)==0
   period*=3**j
  else:
   period=lcm(period,order4(p));assert gcd(period,p)==1
   slope=period*pow(3,-1,p)%p
   t=(-L(k,e,u,v,p))*pow(slope,-1,p)%p
   k+=period*t
   assert L(k,e,u,v,p)==0
   for s in range(1,j):
    d=p**s;r=L(k,e,u,v,d*p);assert r%d==0
    t=(-r//d)*pow(slope,-1,p)%p
    k+=period*d*t
    assert L(k,e,u,v,d*p)==0
   period*=p**j
 assert L(k,e,u,v,m)==0
 return e,k
if __name__=='__main__':
 if len(sys.argv)==4:
  u,v,m=map(int,sys.argv[1:]);e,k=solve(u,v,m)
  print('epsilon',e,'k',k,'c,E mod m',ce(k,e,m))
 else:
  rng=random.Random(442);t=time.perf_counter();maxk=0
  # Exhaust all residues of small moduli; test larger mixed moduli randomly.
  total=0
  for m in range(1,40):
   for u in range(m):
    for v in range(m):
     e,k=solve(u,v,m);maxk=max(maxk,k);total+=1
  for _ in range(1000):
   m=rng.randint(2,10**8)
   e,k=solve(rng.randrange(m),rng.randrange(m),m);maxk=max(maxk,k);total+=1
  print(total,'certificates checked, max compressed A run length',maxk,'time',time.perf_counter()-t)
