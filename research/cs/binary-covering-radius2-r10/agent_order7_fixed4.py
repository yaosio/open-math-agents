"""Exact 84-case obstruction for mixed six-dimensional moving order7 action."""
from itertools import combinations
def mul(a,b):
 r=0
 while b:
  if b&1:r^=a
  a<<=1
  if a&8:a^=11
  b>>=1
 return r
O=[];I={}
for x in range(1,64):
 if x in I:continue
 w=[];y=x
 while y not in I:
  I[y]=len(O);w.append(y);y=mul(y&7,2)|(mul(y>>3,3)<<3)
 assert len(w)==7 and y==x
 O.append(w)
assert len(O)==9 and len(I)==63
P={(i,j):{I[a^b]for a in O[i]for b in O[j]if a!=b}for i in range(9)for j in range(i,9)}
n=0
for S in combinations(range(9),6):
 T=set(range(9))-set(S)
 if any(not T<=P[i,j]for i,j in combinations(S,2)):continue
 if not T<=set.union(*(P[i,i]for i in S)):continue
 print('feasible',S);n+=1
print('all 84 support classes checked; feasible:',n)
assert n==0
