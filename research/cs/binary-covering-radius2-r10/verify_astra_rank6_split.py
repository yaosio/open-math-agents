# Exact arithmetic over all 512 reduced 3x3 matrices, independently normalized
# by the same cyclic symplectic decomposition as rank eight.
from collections import Counter
from astra_rank_bounds_cap16_rmweights import rank
B=[9,18,36];Bset=set(B)
def mat_rank(v):
 rows=[0]*6
 for a in range(6):
  for b in range(a+1,6):
   if ((1<<a)|(1<<b))in v:rows[a]|=1<<b;rows[b]|=1<<a
 return rank(rows)
Q={63^(B[i]|B[j])for i in range(3)for j in range(i+1,3)}
def minwt(r):return 0 if r==0 else 32-(32>>(r//2))
C=Counter()
for x in range(512):
 N=[(1<<i)|(1<<(j+3))for i in range(3)for j in range(3)if x>>(3*i+j)&1]
 # * converts degree4 tensor to complementary degree2.
 S=set()
 for n in N:
  for b in B:
   if not n&b:S.symmetric_difference_update([63^(n|b)])
 r,s=mat_rank(S),mat_rank(Q^S)
 lo=minwt(r)+minwt(s)
 if x not in (0,273):assert lo>=40
 else:assert lo==28
 if lo==40:
  assert (mat_rank(N),mat_rank(Bset^set(N)),r,s)in ((2,4,4,2),(4,2,4,2))
 C[mat_rank(N),r,s,lo]+=1
assert sum(C.values())==512
print('PASS rank-six split all512 matrices, nontrivial minimum',min(t[-1]for t in C if t[-1]>28))
for t,n in sorted(C.items()):print(t,n)
