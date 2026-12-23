"""Independent exact arithmetic replay of the finite saturation certificates.
Completeness is supplied by the analytical/Lean bounds, not the finite ranges alone.
No floating point, probable primes, or native_decide."""
def G(s,L):
 return (s**L-1)//(s-1)

# Cubic reduction: k in 2..65, 3<=s<195, even if s composite.
cubic=0
for k in range(2,66):
 for s in range(3,195):
  D=k*s*s+k*s+k-1
  N=(s+k-1)*(s**3+s*s+s+1)
  cubic+=1
  assert not (N%D==0 and D*(s+k)<=N),(k,s,D,N)

# High exponent: unique candidate s=ceil((A−1)(B−1)/(A+B−1)).
# Do not assume primality of r or s, only the proven bounds and parity.
high=0;eligible=0
for a in range(1,16):
 A=2**(a+1)
 for r in range(3,64,2):
  for b in range(1,10):
   B=r**(b+1)
   if B>65536:continue
   K=(A-1)*(B-1);D=A+B-1
   s=(K+D-1)//D
   if not r<s<=64:continue
   for c in range(4,14):
    high+=1
    if s**c>A*B:continue
    eligible+=1
    assert K*G(s,c+1)!=A*B*s**c,(a,r,b,s,c)
print('cubic pairs tested:',cubic)
print('high-exponent rows tested:',high,'eligible exact equality checks:',eligible)
print('no saturation in either reduced box')
