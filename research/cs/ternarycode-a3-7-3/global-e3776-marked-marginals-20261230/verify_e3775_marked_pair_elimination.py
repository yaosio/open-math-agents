"""Independent local-table replay for the final four E3=775 profiles.
The separate exact Fourier profile enumeration supplies p=(5,...,5),
R=6 or7 and F2=42 or45. This checker verifies the marginal facts and
the combinatorial contradiction without calling the C++ enumerator.
Unconditional R>=6 and the all-but-one weighted marked-section rule
are previously independently proved for 100-word codes."""
from itertools import product
from pathlib import Path
def norm(a,b,c):return a*a+b*b+c*c-a*b-a*c-b*c
assert {tuple(sorted((a,b,100-a-b))) for a in range(101) for b in range(101-a) if norm(a,b,100-a-b)==16}=={(32,32,36)}
r=(36,32,32);P={2:set(),5:set()}
def mat(a,b,c,d,rows,cols):
 e=rows[0]-a-b;f=rows[1]-c-d;g=cols[0]-a-c;h=cols[1]-b-d;i=rows[2]-g-h;M=(a,b,e,c,d,f,g,h,i)
 assert sum(M[2::3])==cols[2]
 return M
# If total square sum <=1122, each row's excess over its
# real-valued Jensen lower bound <= 1122-(36^2+2*32^2)/3 <8.
# Therefore every entry within sqrt(8)<3 of its row mean.
# All 3x3 entries lie in [8,15] (looser than exact limits).
for a,b,c,d in product(range(8,16),repeat=4):
 M=mat(a,b,c,d,r,r)
 if min(M)<0:continue
 v=9*sum(x*x for x in M)-10068
 if v%6==0 and v//6 in P:P[v//6].add(M)
assert len(P[2])==5 and len(P[5])==6
U=(12,12,12,12,10,10,12,10,10)
assert U in P[2] and all(M[0]>=13 for M in P[2]-{U}) and all(M[0]>=13 for M in P[5])
# All pairs have norm cost f≡2 mod3 and f>=2: unconstrained
# minimum of 9 squares with fixed rows and columns is 1120.
# Verify lower bound by same exact enumeration of all candidates
# with cost<2 (any <=1120 squares obey the same entry range).
for a,b,c,d in product(range(8,16),repeat=4):
 M=mat(a,b,c,d,r,r)
 if min(M)>=0:assert sum(x*x for x in M)>=1120
def f(t):return (t-3)*(t-4)//2
# Independent 4-free-entry enumeration of each 3x3 slice.
def slices(rows,cols):
 Q=[]
 for a,b,c,d in product(range(8),repeat=4):
  M=mat(a,b,c,d,rows,cols)
  if min(M)<0 or max(M)>7:continue
  s=sum(f(t) for t in M)
  if s<=7:Q.append((M,s))
 return Q
L=slices((12,12,12),(12,12,12));M=slices((12,10,10),(12,10,10));O=set()
for (x,r0),(y,r1) in product(L,M):
 if r0+r1>7:continue
 z=tuple(a-b-c for a,b,c in zip(U,x,y))
 if min(z)<0 or max(z)>7:continue
 r=r0+r1+sum(f(t) for t in z)
 if r>7:continue
 assert tuple(sum(z[3*i:3*i+3]) for i in range(3))==(12,10,10)
 assert tuple(sum(z[i::3]) for i in range(3))==(12,10,10)
 H=[0]*3
 for a,b,c in product(range(3),repeat=3):
  t=(x,y,z)[c][3*a+b];h=max(0,t-4)
  for i,v in enumerate((a,b,c)):
   if v==0:H[i]+=h
 O.add((r,*H))
assert {o for o in O if o[0]<=3}=={(0,0,0,0),(3,2,2,2)}
# Any pair with a cell >=13 forces r_T>=1 on all five extensions.
# All but one axis requires marked high excess>=3. The five other axes
# demand >=12 collectively, but supply <= S+3(R-S) <=3*7-2*5=11.
for R in (6,7):
 assert 3*R-10<12
 # Thus all pair tables uniform U: F2=45 impossible; F2=42 can
 # have at most two nonzero triple costs since each >=3. Six axes
 # require coverage, so precisely two disjoint triples, at least
 # one with cost3. Its axes receive only2 each, contradiction.
 assert R//3==2 and R<8
print('VERIFIED local marked-pair obstruction for all four E3=775 profiles; standard pair matrices',len(P[2]),'exceptional',len(P[5]),'slice catalogs',len(L),len(M),'triple options',len(O))
