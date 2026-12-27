# Exact complete exclusion of 43 codewords consisting of 20 disjoint
# distance-20 pairs on distinct agreement coordinates plus 3 singles.
# Proof of reductions in notes/PAIR-GRAM-PROJECTION.md. No floating arithmetic.
from itertools import combinations_with_replacement
cases=0;minimum=10**9;profiles=0
for a,b,c in combinations_with_replacement(range(10,20,2),3):
 n11=(a+b-c)//2;n=[21-a-b+n11,n11,a-n11,b-n11]
 if min(n)<0:continue
 profiles+=1;es=sum((d-10)//2 for d in (a,b,c));qs=sum(((d-10)//2)**2 for d in (a,b,c));tests=0;smallest=10**9
 for miss in range(4):
  if not n[miss]:continue
  m=n[:];m[miss]-=1
  # Column Gram baseline with all intercolumn dot products -1.
  base=1280-6*sum(v*v for v in m)-4*m[miss]
  for T in range(61):
   S=290+T+es;Q=690+T+qs;L=2*Q-S-1155
   if not(0<=L and S<=336):continue
   # At most m[miss] exceptional +1 z edges can have slope -12 per budget;
   # all other integer z contributions decrease the trace by at most 4 per budget.
   margin=base-4*L-8*min(L,m[miss])-4*T
   assert margin>0, (a,b,c,miss,T,L,margin)
   cases+=1;tests+=1;minimum=min(minimum,margin);smallest=min(smallest,margin)
 print(a,b,c,'tests',tests,'minMargin',smallest if tests else '-')
assert profiles==20 and cases==114 and minimum==16
print('ALL EXCLUDED: profiles',profiles,'integer cases',cases,'minimum strict margin',minimum)
