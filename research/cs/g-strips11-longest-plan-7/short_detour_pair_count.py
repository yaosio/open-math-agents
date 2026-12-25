"""Exact 7-move repair probability for a fixed cube edge using a partition
of six helper bits into three disjoint pairs, each repair uses target bit once."""
from itertools import product
from fractions import Fraction
from math import prod
F=730
# helper j/k directions; local ternary code on target i and other helper,
# 9 means unconditional. Other four variables fixed; 16 completions
# with no externally true guard for each non-tautological local code.
w=[16]*9+[586];assert sum(w)==F
def reach(rows,bit,rev):
 G=[[]for _ in range(4)]
 for u in range(4):
  for j in range(2):
   e=2*j+1-(u>>j&1);q=rows[e]
   en=q==9 or (q%3 and q%3-1==bit) or (q//3 and q//3-1==(u>>(1-j)&1))
   if en:
    v=u^(1<<j)
    if rev:G[v].append(u)
    else:G[u].append(v)
 seen=1;Q=[0]
 for u in Q:
  for v in G[u]:
   if not seen>>v&1:seen|=1<<v;Q.append(v)
 return seen
cnt=[0,0,0]
for rows in product(range(10),repeat=4):
 R=reach(rows,0,False)&reach(rows,1,True)
 z=prod(w[e]for e in rows)
 if not(R&0b1010):cnt[1]+=z # target guard helper 0
 if not(R&0b1100):cnt[2]+=z # symmetric independent control
 if not(R&0b1110):cnt[0]+=z # both helpers selected
assert cnt[1]==cnt[2]
q1=Fraction(cnt[1],F**4);q2=Fraction(cnt[0],F**4)
# false-only guard set: 64 equally weighted possibilities in target row.
q=((1+2*q1+q2)**3-1)/F
print('conditional helper-pair failure one selected',q1,float(q1),'two selected',q2,float(q2))
print('failure of all pair repairs and nonempty target guard',q,float(q))
for goal in (1,3,5,7):print('goal weight',goal,'rigorous exclusion',float(1-goal*q),1-goal*q)
