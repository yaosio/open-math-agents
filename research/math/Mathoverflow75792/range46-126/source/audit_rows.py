"""Independent exact checker of finite proof data; standard library only."""
import json,math,time,sys
from functools import lru_cache

def E(k):
 if k==0:return 0
 if k==1:return 1
 a,r=divmod(k,3)
 return 3**a if r==0 else 4*3**(a-1) if r==1 else 2*3**a

def G(k):
 if k<7:return [1,1,2,2,4,5,8][k]
 a,r=divmod(k,3);g=[2*3**(a-1)+2,3**a+1,4*3**(a-1)+4][r]
 return max(g,2**(k//2) if k%2==0 else 0)
@lru_cache(None)
def prime(p):return p>=2 and all(p%d for d in range(2,math.isqrt(p)+1))

def cheap(m,k):
 if E(k)<m:return True
 t=next((i for i in range(5) if m%3**(i+1)),5);u=m//3**t
 return u%3!=0 and m==3**t*u and (k<3*t or G(k-3*t)<u)

if __name__=='__main__':
 t0=time.perf_counter();rows=json.load(open(sys.argv[1] if len(sys.argv)>1 else 'intcomplexity/rows45.json'));M={r['m']:r['k'] for r in rows};assert len(M)==len(rows)
 # Algebraic upper bounds exactly rechecked on all finite cost pairs.
 for a in range(1,90):
  for b in range(1,90-a):
   assert E(a)+E(b)<=E(a+b) and E(a)*E(b)<=E(a+b)
   if a>=4 and b>=4:assert E(a)+E(b)<=4+E(a+b-4)
 for a in range(90):
  for b in range(90-a):assert G(a)*G(b)<=G(a+b)
 for k in range(90):
  for t in range(30):
   if 3**t<=1+E(max(0,k-1)):
    assert 3*t<=k and ((1+E(max(0,k-1)))//3**t<=G(k-3*t) or k==3 and t==0)
 def B(n,k,parent):return cheap(n,k) or n<parent and M.get(n,-1)>=k
 count=0;cuts=0
 for r in rows:
  n,k=r['m'],r['k'];assert 2<=n and k<=89 and 4+E(max(0,k-4))<n
  fs=r['fs'];assert math.prod(p**a for p,a in fs)==n and all(prime(p) for p,a in fs)
  for i in range(1,4):assert B(n-i,max(0,k-i),n);cuts+=1
  z=r['code'];ds=[1]
  for p,a in reversed(fs):ds=[p**i*d for i in range(a+1) for d in ds]
  for u in ds:
   v=n//u
   if not 1<u<=v:continue
   a=z%100;z//=100;assert a<k and B(u,a,n) and B(v,k-a-1,n);count+=1
  assert z==0
 assert M[2**45]>=89
 print('checked',len(rows),'rows;',len({p for r in rows for p,a in r['fs']}),'prime facts;',count,'multiplication thresholds;',cuts,'additive blocks;',round(time.perf_counter()-t0,4),'seconds')
