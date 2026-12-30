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
for e3 in range(1140,1144):
 pre=set();after=set();checked=0
 for f1 in range(288):
  budget=90090+10*f1-81*e3
  if budget<0:continue
  for f3 in range(budget//3+1):
   for f4 in range((budget-3*f3)//2+1):
    left=budget-3*f3-2*f4
    if left%5:continue
    f7=left//5;rhs=[4950-e3]+[6*v-99*K(k,0)-2*e3*K(k,3) for k,v in [(1,f1),(3,f3),(4,f4)]]
    rem=[sum(a*b for a,b in zip(row,rhs)) for row in I];checked+=1
    if any(x.denominator!=1 for x in rem):continue
    E=(e3,*map(int,rem))
    if not all(a<=v<=b for v,(a,b) in zip(E,limits)):continue
    FF=[F(99*K(k,0)+2*sum(E[i-3]*K(k,i) for i in range(3,8)),6) for k in range(1,8)]
    if any(x<0 or x.denominator!=1 for x in FF):continue
    assert FF[0]==f1 and FF[2]==f3 and FF[3]==f4 and FF[6]==f7
    if FF[1]+FF[2]<30 or (0<FF[5]<96):continue
    if any(sum(a*b for a,b in zip(c['direction'],E))<c['bound'] for c in cuts):continue
    B1=sum((7-d)*E[d-3] for d in range(3,8));B2=sum(C(7-d,2)*E[d-3] for d in range(3,8));B3=sum(C(7-d,3)*E[d-3] for d in range(3,8))
    assert B1==11319+f1
    if B1 not in env or not env[B1][0]<=B2<=env[B1][1]:continue
    if any(not 5*l<=9*B3-5*s*B2<=5*h for s,l,h in env3[B1]):continue
    pre.add(E)
    if any(all(v>=t and (v-t)%3==0 for v,t in zip(FF,q)) for q in var.get(B1,[])):after.add(E)
 print('E3',e3,'checked',checked,'before variance',len(pre),'after variance',len(after))
 for E in sorted(after):print('survivor',*E)
 ref={tuple(map(int,l.split()[1:6])) for l in (P/"variance-end-1140-43.log").read_text().splitlines() if l.startswith("profile "+str(e3)+" ")};assert after==ref,(e3,len(after),len(ref))
