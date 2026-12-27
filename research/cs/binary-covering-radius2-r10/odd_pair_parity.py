"""Invert unordered pair-XOR parity of an odd subset, up to common translation."""
def elems(x):
 while x:
  t=x&-x;yield t.bit_length()-1;x^=t
def shift(x,t):
 return sum(1<<(v^t) for v in elems(x))
def mul(a,b):
 s=0
 for x in elems(a):s^=shift(b,x)
 return s
def q(a):
 p=0;v=list(elems(a))
 for i,x in enumerate(v):
  for y in v[:i]:p^=1<<(x^y)
 return p
def invert(P,r):
 """Return an odd representative or None if P is outside the image."""
 if P&1 or P.bit_length()>1<<r:return None
 if not r:return 1
 n=1<<(r-1);a=P&((1<<n)-1);b=P>>n
 if b.bit_count()%2:return None
 f=invert(a^q(b),r-1)
 if f is None:return None
 g=mul(f,b);v=f|(g<<n)
 assert v.bit_count()%2 and q(v)==P
 return v
def center(A):return shift(A,__import__('functools').reduce(int.__xor__,elems(A),0))
if __name__=='__main__':
 import random,time
 for r in range(1,5):
  n=1<<r
  for a in range(1,1<<n):
   if a.bit_count()%2:
    b=invert(q(a),r);assert b is not None and center(a)==center(b)
  print('PASS all odd subsets dimension',r,flush=True)
 rng=random.Random(42)
 for r in range(5,11):
  for _ in range(150):
   n=1<<r;a=sum(1<<x for x in rng.sample(range(n),rng.randrange(1,n,2)))
   assert center(a)==center(invert(q(a),r))
  print('PASS 150 random subsets dimension',r,flush=True)
