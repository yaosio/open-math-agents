"""Tan 2022/2025 strong-completeness constructions (arXiv:2201.06306,
Definitions 5,17 and Theorem 4). Generate without running external code.
Check projected results separately."""
from pathlib import Path
def tan(n,s):
 if s>1:assert n>=4*s+1 and (n-3)%(2*s-1)==0
 R=[None,list(range(1,n+1)),list(range(1,n))]
 phi=list(range(n-s+2,n+1));rev=phi[::-1]
 for k in range(3,n+1):
  p=R[k-1];h=[R[k-2][-1]]
  if k==n:r=h+p
  elif s==1 or k<=s+1 or k>n-s:r=h+p[:-1]
  elif k==n-s:r=h+p[:s-1]+p[2*s-2:-1]+rev
  elif k%(2*s-1)==(s+2)%(2*s-1):
   if k==s+2:r=h+p[s-1:-s]+phi+p[-s:-1]
   else:r=h+p[:s-1]+p[2*s-2:-s]+phi+p[-s:-1]
  elif k%(2*s-1)==2%(2*s-1):r=h+p[:-s]
  elif k%(2*s-1)==3%(2*s-1):r=h+rev+p[:-1]
  else:r=h+p[:-1]
  assert len(r)==len(set(r)),(n,s,k,r);R.append(r)
 return [v for S in R[1:]for v in [n+1]+S]+[n+1]
for n,s in [(9,2),(12,2),(15,2),(18,2),(13,3),(18,3),(15,1),(13,1)]:
 W=tan(n,s);p=f'tan-{n+1}-s{s}.txt';Path(p).write_text(' '.join(map(str,W))+'\n');print(p,len(W))
# Explicit Schoenfield 2009 n16 construction from OEIS A062714; use as data.
S='123456789a bcdefg1234 56789abcde f1g2345678 9abcde1f2g 3456789abc d1e2f3g456 789abc1d2e 3f4g56789a b1c2d3e4f5 g6789a1b2c 3d4e5f6g78 91a2b3c4d5 e6f7g8192a 3b4c5d6e7f 18g293a4b5 c6d17ef82g 394a5b16cd 7ef283g491 56abcd7e2f 3814569abc dg72e13456 89abcdf'.replace(' ','')
assert len(S)==227
Path('schoenfield16.txt').write_text(' '.join(str(int(c,17))for c in S)+'\n')
