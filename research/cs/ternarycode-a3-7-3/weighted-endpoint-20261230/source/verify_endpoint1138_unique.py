"""Independent exact endpoint enumeration via F1,F3,F4, not E4/E5 loops."""
from fractions import Fraction as F
from math import comb,ceil
from pathlib import Path
import json
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(k,i):return sum((-1)**j*2**(k-j)*C(i,j)*C(7-i,k-j) for j in range(k+1))
D=list(range(4,8));R=[[1]*4]+[[2*K(k,d) for d in D] for k in (1,3,4)]
# exact inverse
A=[[F(x) for x in row]+[F(i==j) for j in range(4)] for i,row in enumerate(R)]
for i in range(4):
 j=next(j for j in range(i,4) if A[j][i]);A[i],A[j]=A[j],A[i];a=A[i][i];A[i]=[x/a for x in A[i]]
 for j in range(4):
  if j==i:continue
  a=A[j][i];A[j]=[x-a*y for x,y in zip(A[j],A[i])]
I=[row[4:] for row in A]
P=Path('../scratch-cache');env={};env3={};var={}
for l in (P/'global-marginal-envelope54-celllower.txt').read_text().splitlines():
 if l.startswith('bound '):_,b,x,y=l.split();env[int(b)]=(int(x),int(y))
for l in (P/'global-marginal-b3-envelope.txt').read_text().splitlines():
 if l.startswith('bound '):_,b,s,x,y=l.split();env3.setdefault(int(b),[]).append(tuple(map(int,(s,x,y))))
for l in (P/'global-fourier-variance-envelope.txt').read_text().splitlines():
 if l.startswith('pattern '):_,b,a,c,d,*f=l.split();var.setdefault(int(b),[]).append(list(map(int,f)))
cuts=json.loads((P/'hole-radial-joint-all-selected.json').read_text())
limits=[(775,1147),(1260,1752),(481,1411),(959,1770),(46,347)]
# Every possible covariance graph profile with enough weighted budget
# for E3=1138 was exhaustively catalogued separately (only3 diag types).
P0={};diag=None
for l in (P/'endpoint1138-weighted-profiles.log').read_text().splitlines():
 if l.startswith('case '):_,a,b,c,_=l.split();diag=tuple(map(int,(a,b,c)));P0[diag]=[]
 elif l.startswith('profile '):P0[diag].append(tuple(map(int,l.split()[1:])))
 elif l.startswith('nodes '):assert 'cap 0' in l
assert len(P0)==3
eligible={}
for l in (P/'global-fourier-variance-envelope.txt').read_text().splitlines():
 if l.startswith('pattern '):_,b,a,c,d,*v=l.split();t=tuple(map(int,(a,c,d)));b=int(b)
 else:continue
 if t in P0:eligible.setdefault(b,[]).extend((t,q) for q in P0[t])
survivors=set();checked=0;E3=1138
for b,qs in eligible.items():
 f1=b-11319;budget=90090+10*f1-81*E3
 if budget<0:continue
 for t,q in qs:
  c3,c4,c7=q[1],q[2],q[5]
  extra=budget-3*c3-2*c4-5*c7
  if extra<0:continue
  for i in range(extra//9+1):
   for j in range((extra-9*i)//6+1):
    z=extra-9*i-6*j
    if z%15:continue
    f3=c3+3*i;f4=c4+3*j;f7=c7+3*(z//15)
    rhs=[4950-E3]+[6*v-99*K(k,0)-2*E3*K(k,3) for k,v in [(1,f1),(3,f3),(4,f4)]]
    rem=[sum(a*b for a,b in zip(row,rhs)) for row in I];checked+=1
    if any(x.denominator!=1 for x in rem):continue
    E=(E3,*map(int,rem))
    if not all(a<=v<=b for v,(a,b) in zip(E,limits)):continue
    FF=[F(99*K(k,0)+2*sum(E[i-3]*K(k,i) for i in range(3,8)),6) for k in range(1,8)]
    if any(x<0 or x.denominator!=1 for x in FF):continue
    assert FF[0]==f1 and FF[2]==f3 and FF[3]==f4 and FF[6]==f7
    if any(v<u or (v-u)%3 for v,u in zip(FF[1:],q)):continue
    if FF[1]+FF[2]<30 or (0<FF[5]<96):continue
    if any(sum(a*b for a,b in zip(c['direction'],E))<c['bound'] for c in cuts):continue
    B1=sum((7-d)*E[d-3] for d in range(3,8));B2=sum(C(7-d,2)*E[d-3] for d in range(3,8));B3=sum(C(7-d,3)*E[d-3] for d in range(3,8))
    assert B1==b
    if B1 not in env or not env[B1][0]<=B2<=env[B1][1]:continue
    if any(not 5*l<=9*B3-5*s*B2<=5*h for s,l,h in env3[B1]):continue
    survivors.add((E,t,tuple(FF),q))
print('exact Fourier-budget cases checked',checked)
for E,t,F,q in sorted(survivors):print('survivor',E,'diagonal',t,'F',F,'charges',q)
assert survivors=={((1138,1378,583,1677,174),(7,0,0),(210,1497,0,6,31065,1641,0),(0,0,0,0,0,0))}
