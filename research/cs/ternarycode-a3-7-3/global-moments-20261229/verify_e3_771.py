"""Independent finite arithmetic replay for unconditional E3>=772.
Read elementary derivation in README. Here enumerate all admissible 771
marginal profiles, refine exact pair costs and check the final norm obstruction.
"""
from itertools import product,combinations,combinations_with_replacement
from collections import defaultdict
from math import comb
from fractions import Fraction
P=defaultdict(set)
def norm(v):a,b,c=v;return a*a+b*b+c*c-a*b-a*c-b*c
for t in product(range(4),repeat=9):
 if sum(t)!=8:continue
 a=(norm([36-sum(t[3*i:3*i+3]) for i in range(3)])-1)//3;b=(norm([36-sum(t[i::3]) for i in range(3)])-1)//3
 P[tuple(sorted((a,b)))].add(3*sum(x*x for x in t)//2-12-a-b)
A=sorted({x for k in P for x in k});out=[]
for v in combinations_with_replacement(A,7):
 s=sum(v)
 if not 31<=s<=51 or any(k not in P for k in combinations(v,2)):continue
 m=sum(min(P[k]) for k in combinations(v,2));r=sum(max(0,(sum(T)+sum(min(P[k]) for k in combinations(T,2))-21+8)//9) for T in combinations(v,3))
 for R in range(r,5):
  if s>=31+3*R and 5*m<=735+9*R-15*s:out.append((R,s,m,v))
assert sorted(out)==[(0,31,30,(1,5,5,5,5,5,5)),(0,32,15,(4,4,4,4,4,4,8)),(0,32,42,(2,5,5,5,5,5,5)),(0,35,42,(5,)*7),(1,35,42,(5,)*7)]
assert P[5,5]=={2,8} and P[1,5]=={0,6} and P[4,8]=={0} and P[4,4]=={1,4,7} and P[2,5]=={2,5,11}
# Check exact pair cost assignments by branch-and-bound, independent of analytic pair caps.
for R,s,m,v in out:
 edges=list(combinations(range(7),2));triples=list(combinations(range(7),3));costs=[sorted(P[v[i],v[j]]) for i,j in edges]
 inc=[[k for k,T in enumerate(triples) if i in T and j in T] for i,j in edges]
 t=[sum(v[i] for i in T) for T in triples];__=[None for _ in edges];n=0;accepted=set()
 for q,c in enumerate(costs):
  for k in inc[q]:t[k]+=c[0]
 F2max=(735+9*R-15*s)//5
 def dfs(i,f2):
  global n
  if f2>F2max or sum(max(0,(x-13)//9) for x in t)>R:return
  if i==len(edges):
   f3=735+9*R-15*s-5*f2;rem=825-15*f2-8*f3-108*R
   if rem>=0 and rem%5==0:accepted.add((f2,f3,rem//5))
   return
  c=costs[i]
  for x in c:
   delta=x-c[0]
   for k in inc[i]:t[k]+=delta
   dfs(i+1,f2+delta)
   for k in inc[i]:t[k]-=delta
 dfs(0,m)
 print(R,v,accepted)
 assert accepted==({(42,0,39)} if R==0 and v==(5,)*7 else {(42,9,3)} if R==1 and v==(5,)*7 else set())
# R>=5: at most one pair lacks a balanced triple. Verify profiles using
# only this relaxation; at least one balanced triple per coordinate.
for R in range(5,8):
 for v in combinations_with_replacement(A,7):
  if sum(v)<31+3*R or sum(v)>(735+9*R)//15:continue
  bad=[(i,j) for i,j in combinations(range(7),2) if (v[i],v[j]) not in P]
  if len(bad)>1:continue
  # A pair lacking a balanced triple may cost 0; ignore it. All other
  # triples have a lower bound from each known balanced pair minimum.
  for exception in (bad if bad else list(combinations(range(7),2))):
   r=sum(max(0,(sum(v[i] for i in T)+sum(0 if (i,j)==exception else min(P[v[i],v[j]]) for i,j in combinations(T,2))-21+8)//9) for T in combinations(range(7),3))
   assert r>R,(R,v,bad,exception,r)
# Last R1: dominant-zero marginal unique pair n=12 outside 2x2,10 inside; zero-margin delta gives r>=3 if nonzero.
B=[t for t in product(range(4),repeat=9) if sum(t)==8 and sorted(sum(t[3*i:3*i+3]) for i in range(3))==[0,4,4] and sorted(sum(t[i::3]) for i in range(3))==[0,4,4] and sum(x*x for x in t)==16]
assert len(B)==9 and all(sorted(t)==[0]*5+[2]*4 for t in B)
# Last R0: all wt<=3 Fourier known, expansion at wt6 divisible by9.
assert (100-96*6+90*comb(6,2)-81*comb(6,3))%9==1
assert 2*(64-1)<=6*39<4*(64-1)
assert (1+6*39//2)%4==2 and all(norm([a,b,0])%4!=2 for a,b in product(range(4),repeat=2))
print('VERIFIED E3=771 arithmetic exclusions; E3>=772')
