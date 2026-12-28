# Reproducible diagnostic: Edel–Pott GF(64), eprint 2008/313, Thm11 Remark3.
# Table evaluated with field polynomial 0x5b. Check all single-output-bit
# switch functions simultaneously by exact binary incidence row span.
from itertools import combinations
from collections import Counter
f=[0,19,27,52,6,19,31,54,56,16,53,51,14,32,19,19,0,31,60,31,58,35,4,33,49,21,27,17,59,25,1,13,2,35,14,1,28,59,0,9,15,21,7,33,33,61,43,11,19,62,56,59,49,26,10,15,23,1,56,18,5,21,40,4]
q=64
assert all(len({f[x]^f[x^d] for x in range(q)})==q//2 for d in range(1,q))
W={abs(sum((-1)**(((a&x).bit_count()^(2&f[x]).bit_count())%2) for x in range(q))) for a in range(q)}-{0}
assert W=={8,16} # component 2 nonplateaued
planes=[[] for _ in range(q)]; inc=[[0]*q for _ in range(q)]; cnt=[[0]*q for _ in range(q)]
for a,b,c in combinations(range(q),3):
 x=a^b^c
 if x<c:continue
 s=f[a]^f[b]^f[c]^f[x];assert s
 p=(1<<a)|(1<<b)|(1<<c)|(1<<x);planes[s].append(p)
 for y in (a,b,c,x):inc[y][s]^=p;cnt[y][s]+=1
assert sum(map(len,planes))==10416
assert all(cnt[a][c]%2==1 for a in range(q) for c in range(1,q))
print('parity histogram',Counter(cnt[a][c] for a in range(q) for c in range(1,q)))
def rem(x,B):
 while x:
  i=x.bit_length()-1
  if i not in B:return x
  x^=B[i]
 return 0
for d in range(1,q):
 B={}
 for p in planes[d]:
  y=rem(p,B)
  if y:B[y.bit_length()-1]=y
 for a in range(q):
  for c in range(1,q):
   if c!=d and c<(c^d):assert rem(inc[a][c]^inc[a][c^d],B)==0,(d,a,c)
 print(d,len(B))
